/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalResiduePresentation
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SymmetricPrincipalMinor
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalFrameProjection
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois

/-! A bounded binary endpoint divisor, chosen in the ground residue
field. It retains one fixed invertible principal block and an active
common-radical output whenever the common radical is positive. -/
public noncomputable section
open Matrix Module MvPolynomial
open DimensionGrowth.SixRegular DimensionGrowth.RegularRadical DimensionGrowth.MovingEightPair
open scoped Classical
namespace DimensionGrowth.MovingRadical
variable {k : Type} [Field k] {N r : ℕ}

/-- Every nonzero binary form of positive degree gives a Galois-stable
admissible complement of at most its degree many geometric directions. -/
theorem polynomialOpen {m : ℕ} (hm : 0<m) (D : Poly k 2) (homD : D.IsHomogeneous m) (nonzero : D≠0) :
    ∃ H : Submodule (Alg k) (Vec (Alg k) 2),
      admissibleOpen H {t | eval t (geometric D)≠0} (2+m+1) := by
  let ι := algebraMap k (Alg k)
  let G := geometric D
  have hom : G.IsHomogeneous m := homD.map ι
  have nz : G≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr nonzero
  obtain ⟨S,cap,roots⟩ := binary_rootLines hm hom nz
  have origin : eval (0:Vec (Alg k) 2) G=0 := by simpa [zero_pow hm.ne'] using hom.eval_smul (0:Alg k) 0
  obtain ⟨γ,mem,_⟩ := (roots _).mp origin
  let U : Chart (Alg k) 2 := ⟨[],[G]⟩
  have small : U.bounded m := by simpa [U,Chart.bounded,hom.totalDegree_le] using (show 1 ≤ m by omega)
  have carrier : U.carrier={t | eval t (geometric D)≠0} := by ext; simp [U,Chart.carrier,G]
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

/-- A maximal member over k supplies a single principal chart. Its
determinant is an original-field binary form of degree r. -/
theorem principalChart (P : Pencil k N) (peak : ∃ t : Vec k 2,(P.matrix t).rank=r) :
    ∃ (I : Fin r ↪ Fin N) (D : Poly k 2),D.IsHomogeneous r ∧ D≠0 ∧
      ∀ t,eval t D=((P.matrix t).submatrix I I).det := by
  obtain ⟨t,rt⟩ := peak
  obtain ⟨I,unit⟩ := symmetric_principalMinor (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _)) r rt
  let D := ((pencilPolynomial P).submatrix I I).det
  have value (v : Vec k 2) : eval v D=((P.matrix v).submatrix I I).det := by
    rw [show D=((pencilPolynomial P).submatrix I I).det from rfl,RingHom.map_det,←P.eval_matrix v]; rfl
  have hom : D.IsHomogeneous r := detHom _ (fun i j ↦ by
    change (X (0 : Fin 2)*C (P.M₀ (I i) (I j))+X 1*C (P.M₁ (I i) (I j))).IsHomogeneous 1
    rw [mul_comm (X 0),mul_comm (X 1)]
    exact ((isHomogeneous_X k _).C_mul _).add ((isHomogeneous_X k _).C_mul _))
  exact ⟨I,D,hom,fun z ↦ (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp unit))
    ((value t).symm.trans (z ▸ map_zero _)),value⟩

/-- The positive-radical chart marks one fixed nonzero binary output.
When the common radical is zero the principal chart suffices for the
single transform. Subsequent refinements of either open preserve the
same rank and binary-output tests. -/
theorem endpointDivisor (P : Pencil k N) (peak : ∃ t : Vec k 2,(P.matrix t).rank=r)
    (maximum : ∀ t,(P.matrix t).rank≤r)
    (outputs : ∀ a∈P.commonRadical,a≠0 → radicalOutput P a≠0) :
    ∃ (I : Fin r ↪ Fin N) (d : ℕ) (D : Poly k 2),r≤d ∧ d≤r+2 ∧ D.IsHomogeneous d ∧ D≠0 ∧
      (∀ t,eval t D≠0 → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) ∧
      (0<finrank k P.commonRadical → ∃ a∈P.commonRadical,∀ t,eval t D≠0 → eval t (radicalOutput P a)≠0) := by
  obtain ⟨I,A,hom,nz,values⟩ := principalChart P peak
  have rank (t : Vec k 2) (openA : eval t A≠0) : (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0 := by
    have minor := values t ▸ openA
    exact ⟨le_antisymm (maximum t) ((flagFrame_rank_iff_minor (P.matrix t) r).mpr ⟨I,I,minor⟩),minor⟩
  by_cases positive : 0<finrank k P.commonRadical
  · obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp positive)
    let H := radicalOutput P a
    refine ⟨I,r+2,A*H,by omega,le_rfl,hom.mul (RegularRadical.output_hom P a),mul_ne_zero nz (outputs a ha na),?_,?_⟩
    · intro t ht; rw [map_mul,mul_ne_zero_iff] at ht; exact rank t ht.1
    · exact fun _ ↦ ⟨a,ha,fun t h ↦ right_ne_zero_of_mul (by simpa only [map_mul] using h : eval t A*eval t H≠0)⟩
  · exact ⟨I,r,A,le_rfl,by omega,hom,nz,rank,fun h ↦ (positive h).elim⟩

end DimensionGrowth.MovingRadical
