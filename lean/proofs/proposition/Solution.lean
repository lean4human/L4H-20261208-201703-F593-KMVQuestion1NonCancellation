import Mathlib
import Target

private abbrev f593K.{u} : Type u := ULift.{u} ℚ

private def f593MatA.{u} : Matrix (Fin 2) (Fin 2) (f593K.{u}) :=
  ![![(1 : f593K.{u}), (1 : f593K.{u})], ![(-1 : f593K.{u}), (-1 : f593K.{u})]]

private def f593MatB.{u} : Matrix (Fin 2) (Fin 2) (f593K.{u}) :=
  ![![(1 : f593K.{u}), (1 : f593K.{u})], ![(1 : f593K.{u}), (1 : f593K.{u})]]

private lemma f593_one_ne_zero.{u} : (1 : f593K.{u}) ≠ 0 := one_ne_zero

private lemma f593_neg_one_ne_zero.{u} : (-1 : f593K.{u}) ≠ 0 := by
  intro h
  have h1 : (1 : f593K.{u}) = 0 := neg_eq_zero.mp h
  exact one_ne_zero h1

private lemma f593_nondegA.{u} : KMVQuestion1Nondegenerate f593MatA.{u} := by
  intro i
  fin_cases i
  · exact ⟨0, f593_one_ne_zero.{u}⟩
  · exact ⟨0, f593_neg_one_ne_zero.{u}⟩

private lemma f593_nondegB.{u} : KMVQuestion1Nondegenerate f593MatB.{u} := by
  intro i
  fin_cases i
  · exact ⟨0, f593_one_ne_zero.{u}⟩
  · exact ⟨0, f593_one_ne_zero.{u}⟩

private lemma f593_not_highBalanceA.{u} : ¬ KMVQuestion1HighBalance f593MatA.{u} := by
  intro h
  rcases h 0 with ⟨d, hd, hdiv⟩
  have hloop : KMVQuestion1Walk f593MatA.{u} 0 0 1 := by
    have h0 : KMVQuestion1Walk f593MatA.{u} 0 0 (0 + 1) :=
      KMVQuestion1Walk.forward (KMVQuestion1Walk.nil 0) f593_one_ne_zero.{u}
    simpa using h0
  have hd1 : (d : ℤ) ∣ 1 := hdiv 0 ⟨0, KMVQuestion1Walk.nil 0⟩ 1 hloop
  have hle : d ≤ 1 := by
    have hnat : d ∣ 1 := Int.ofNat_dvd.mp hd1
    exact Nat.le_of_dvd (by decide) hnat
  omega

private lemma f593_prodA_sq_eq_zero.{u} (u_vec v_vec : Fin 2 → f593K.{u}) :
    KMVQuestion1Product f593MatA.{u}
      (KMVQuestion1Product f593MatA.{u} u_vec v_vec)
      (KMVQuestion1Product f593MatA.{u} u_vec v_vec) = 0 := by
  ext j
  fin_cases j <;>
    simp [KMVQuestion1Product, f593MatA, Fin.sum_univ_two]

private lemma f593_not_iso_B_A.{u} : ¬ KMVQuestion1Iso f593MatB.{u} f593MatA.{u} := by
  rintro ⟨f, hmul⟩
  let e0 : Fin 2 → f593K.{u} := ![(1 : f593K.{u}), 0]
  let p : Fin 2 → f593K.{u} := KMVQuestion1Product f593MatB.{u} e0 e0
  have hpp_ne : KMVQuestion1Product f593MatB.{u} p p ≠ 0 := by
    intro hzero
    have h0 := congr_fun hzero 0
    have hval : KMVQuestion1Product f593MatB.{u} p p 0 = (2 : f593K.{u}) := by
      simp [p, e0, KMVQuestion1Product, f593MatB, Fin.sum_univ_two]
      ring
    rw [hval] at h0
    have hq : ((2 : ℚ) : ℚ) = 0 := congr_arg ULift.down h0
    norm_num at hq
  have hf_ne : f (KMVQuestion1Product f593MatB.{u} p p) ≠ 0 := by
    intro hf0
    exact hpp_ne (f.injective (by rw [hf0, map_zero]))
  have hf_eq : f (KMVQuestion1Product f593MatB.{u} p p) = 0 := by
    rw [hmul, hmul]
    exact f593_prodA_sq_eq_zero.{u} (f e0) (f e0)
  exact hf_ne hf_eq

private def f593Swap : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) :=
  Equiv.swap ((0 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (1 : Fin 2))

private lemma f593_iso_tensor.{u} :
    KMVQuestion1Iso (KMVQuestion1Tensor f593MatA.{u} f593MatB.{u})
      (KMVQuestion1Tensor f593MatA.{u} f593MatA.{u}) := by
  refine ⟨LinearEquiv.funCongrLeft (f593K.{u}) (f593K.{u}) f593Swap, ?_⟩
  intro x y
  ext ⟨j1, j2⟩
  fin_cases j1 <;> fin_cases j2 <;>
    simp [LinearEquiv.funCongrLeft, f593Swap, KMVQuestion1Product,
      KMVQuestion1Tensor, f593MatA, f593MatB, Fintype.sum_prod_type,
      Fin.sum_univ_two, Equiv.swap_apply_def] <;>
    ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hiff := h f593K 2 f593MatA f593_nondegA
  have hlhs :
      ∃ (m l : ℕ) (B : Matrix (Fin m) (Fin m) f593K) (C : Matrix (Fin l) (Fin l) f593K),
        KMVQuestion1Nondegenerate B ∧ KMVQuestion1Nondegenerate C ∧
          ¬ KMVQuestion1Iso B C ∧
          KMVQuestion1Iso (KMVQuestion1Tensor f593MatA B) (KMVQuestion1Tensor f593MatA C) :=
    ⟨2, 2, f593MatB, f593MatA, f593_nondegB, f593_nondegA, f593_not_iso_B_A, f593_iso_tensor⟩
  exact f593_not_highBalanceA (hiff.mp hlhs)
