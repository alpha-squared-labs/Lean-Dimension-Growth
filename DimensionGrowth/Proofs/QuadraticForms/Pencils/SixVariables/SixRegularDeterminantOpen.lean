/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankLocal
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois

/-! Geometric endpoint masks on the original residue-field grid. The
marked hyperplane can be geometric even when the determinant has no
ground-field root. The whole complement is defined over the residue field. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k] {n m : ℕ}

def determinantOpen (P : Pencil k m) : Set (Vec (Alg k) 2) :=
  {t | eval t (geometric (pencilPolynomial P).det)≠0}

theorem determinantOpen_admissibleAt (hm : 0<m) (P : Pencil k m) (reg : P.regular) :
    ∃ H : Submodule (Alg k) (Vec (Alg k) 2),admissibleOpen H (determinantOpen P) (2+m+1) := by
  let ι := algebraMap k (Alg k)
  let D := (pencilPolynomial P).det
  let G := geometric D
  have hom : G.IsHomogeneous m := (memberDeterminant_homogeneous P).map ι
  have nz : G≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr (memberDeterminant_nonzero P reg)
  obtain ⟨S,cap,roots⟩ := binary_rootLines hm hom nz
  have origin : eval (0:Vec (Alg k) 2) G=0 := by simpa [zero_pow hm.ne'] using hom.eval_smul (0:Alg k) 0
  obtain ⟨γ,mem,_⟩ := (roots _).mp origin
  let U : Chart (Alg k) 2 := ⟨[],[G]⟩
  have small : U.bounded m := by simpa [U,Chart.bounded,hom.totalDegree_le] using (show 1 ≤ m by omega)
  have carrier : U.carrier=determinantOpen P := by ext; simp [U,Chart.carrier,determinantOpen,G,D]
  let planes := S.toList.map Projectivization.submodule
  refine ⟨γ.submodule,carrier ▸ Chart.complexity_carrier small,planes,List.mem_map.mpr ⟨γ,by simpa using mem,rfl⟩,?_,?_,?_,?_⟩
  · simp [planes]; omega
  · intro H hH
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hH
    rw [q.finrank_submodule]
  · ext x
    change (eval x G≠0) ↔ _
    simp [planes,roots]
  · intro σ x
    change eval (extendVec σ.toRingHom x) (geometric D)≠0 ↔ eval x (geometric D)≠0
    rw [geometricAut_eval]
    simp

theorem determinantOpen_originalAt (hm : 0<m) (N : Vec k n →ₗ[k] Vec k 2) (onto : Function.Surjective N)
    (P : Pencil k m) (reg : P.regular) :
    let Q := (N.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
    (∃ H : Submodule (Alg k) (Vec (Alg k) n),admissibleOpen H (Q ⁻¹' determinantOpen P) (n+(2+m+1))) ∧
    ∀ x : Vec k n,geomGrid (Q ⁻¹' determinantOpen P) x ↔ (P.matrix (N x)).det≠0 := by
  intro Q
  obtain ⟨H,adm⟩ := determinantOpen_admissibleAt hm P reg
  refine ⟨⟨_,admissibleOpen_quotientPreimage N adm (geometricQuotient_surjective N onto)⟩,?_⟩
  intro x
  let ι := algebraMap k (Alg k)
  change eval (Q (extendVec ι x)) (map ι (pencilPolynomial P).det)≠0 ↔ _
  rw [show Q (extendVec ι x)=ι ∘ (N x) from geometricQuotient_extendVec N x,←MvPolynomial.map_eval,memberDeterminant_eval]
  simp

theorem determinantOpen_admissible (P : Pencil k 6) (reg : P.regular) :
    ∃ H : Submodule (Alg k) (Vec (Alg k) 2),admissibleOpen H (determinantOpen P) 9 :=
  determinantOpen_admissibleAt (by decide) P reg

theorem determinantOpen_original (N : Vec k n →ₗ[k] Vec k 2) (onto : Function.Surjective N)
    (P : Pencil k 6) (reg : P.regular) :
    let Q := (N.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
    (∃ H : Submodule (Alg k) (Vec (Alg k) n),admissibleOpen H (Q ⁻¹' determinantOpen P) (n+9)) ∧
    ∀ x : Vec k n,geomGrid (Q ⁻¹' determinantOpen P) x ↔ (P.matrix (N x)).det≠0 :=
  determinantOpen_originalAt (by decide) N onto P reg

end DimensionGrowth.SixRegular
