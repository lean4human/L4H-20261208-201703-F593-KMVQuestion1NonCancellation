import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Int.Basic

universe u

variable {K : Type u} [Field K]

/-- The product on coordinate vectors for the table e_i² = ∑ j, M i j • e_j. -/
def KMVQuestion1Product {I : Type} [Fintype I] (M : Matrix I I K)
    (x y : I → K) : I → K :=
  fun j => ∑ i, x i * y i * M i j

/-- Each square of a natural basis vector is nonzero. -/
def KMVQuestion1Nondegenerate {I : Type} (M : Matrix I I K) : Prop :=
  ∀ i, ∃ j, M i j ≠ 0

/-- An arbitrary multiplicative linear equivalence, with no basis-preservation condition. -/
def KMVQuestion1Iso {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I I K) (N : Matrix J J K) : Prop :=
  ∃ f : (I → K) ≃ₗ[K] (J → K), ∀ x y,
    f (KMVQuestion1Product M x y) = KMVQuestion1Product N (f x) (f y)

/-- The structure table in the tensor product of two natural bases. -/
def KMVQuestion1Tensor {I J : Type} (M : Matrix I I K) (N : Matrix J J K) :
    Matrix (I × J) (I × J) K :=
  fun i j => M i.1 j.1 * N i.2 j.2

/-- Finite walks using the support arrows of a table in either direction.
The orientation of each traversal is retained, including at a loop. -/
inductive KMVQuestion1Walk {I : Type} (M : Matrix I I K) : I → I → ℤ → Prop where
  | nil (i : I) : KMVQuestion1Walk M i i 0
  | forward {i j l : I} {w : ℤ} (path : KMVQuestion1Walk M i j w)
      (edge : M j l ≠ 0) : KMVQuestion1Walk M i l (w + 1)
  | backward {i j l : I} {w : ℤ} (path : KMVQuestion1Walk M i j w)
      (edge : M l j ≠ 0) : KMVQuestion1Walk M i l (w - 1)

/-- In each weak component, a common divisor greater than one divides every
closed-walk weight. For a nondegenerate table this tests whether the
component's balance is greater than one. -/
def KMVQuestion1HighBalance {I : Type} (M : Matrix I I K) : Prop :=
  ∀ i, ∃ d : ℕ, 1 < d ∧
    ∀ j, (∃ w : ℤ, KMVQuestion1Walk M i j w) →
      ∀ w : ℤ, KMVQuestion1Walk M j j w → (d : ℤ) ∣ w

/-- Kaygorodov–Martín González–Viruel, Question 1, in its tensor formulation. -/
def wishpool_target_prop : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (A : Matrix (Fin n) (Fin n) k),
    KMVQuestion1Nondegenerate A →
      ((∃ (m l : ℕ) (B : Matrix (Fin m) (Fin m) k) (C : Matrix (Fin l) (Fin l) k),
        KMVQuestion1Nondegenerate B ∧ KMVQuestion1Nondegenerate C ∧
          ¬ KMVQuestion1Iso B C ∧
          KMVQuestion1Iso (KMVQuestion1Tensor A B) (KMVQuestion1Tensor A C)) ↔
      KMVQuestion1HighBalance A)
