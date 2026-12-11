/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeQuadricLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.AmbientSmoothCentre

/-! Every point off the projected tangent space has one lift. Over the
projected tangent space every nonempty geometric fibre is the whole
affine line. These statements hold for the original representative cones. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d c : ℕ}

omit [IsAlgClosed k] [CharZero k] in
private theorem quadric_gradient_matrix {Q : Poly k n} (hom : Q.IsHomogeneous 2) (p : Vec k n) :
    gradientAt Q p=quadricHessian k n Q *ᵥ p := by
  funext j
  change eval p (pderiv j Q)=_
  rw [(quadricHessian_spec hom).2.1 j]
  simp [linForm,mulVec,dotProduct]

/-- The differentials of the quadratic equations already cut out the full
tangent space at a nonvertex point. -/
theorem minimalDegree_mem_tangent_iff_quadrics {S : Set (Vec k (n+1))} (cl : closedCone S)
    (pr : (vanishingIdeal k S).IsPrime) (sp : Submodule.span k S=⊤) (deg : coneDegree S d (c+2))
    (size : d+c+1=n) (p : Vec k (n+1)) (on : p∈S) (nonvertex : ∃ x∈S,∃ a : k,x+a • p∉S)
    (x : Vec k (n+1)) :
    x∈curveConeTangent (vanishingIdeal k S) p ↔ ∀ q : coneQuadrics S,(quadricHessian k (n+1) q.val *ᵥ p) ⬝ᵥ x=0 := by
  let R := ((polarEvaluation p).domRestrict (coneQuadrics S)).range
  let U := curveConeTangent (vanishingIdeal k S) p
  have characterization (v : Vec k (n+1)) : v∈coordinateAnnihilator R ↔
      ∀ q : coneQuadrics S,(quadricHessian k (n+1) q.val *ᵥ p) ⬝ᵥ v=0 := by
    rw [mem_coordinateAnnihilator]
    constructor
    · intro van q
      rw [←quadric_gradient_matrix q.property.1,dotProduct_comm]
      exact van _ ⟨q,rfl⟩
    · rintro van _ ⟨q,rfl⟩
      exact (dotProduct_comm v (gradientAt q.val p)).trans (quadric_gradient_matrix q.property.1 p ▸ van q)
  have sub : U≤coordinateAnnihilator R := by
    intro v hv
    apply (characterization v).mpr
    intro q
    rw [←quadric_gradient_matrix q.property.1,dotProduct_comm]
    exact (eval_polar_eq_dot_gradient ..).symm.trans ((mem_curveConeTangent ..).mp hv q.val q.property.2)
  have rank : finrank k R=c+1 := minimalDegree_nonvertex_polarRank cl pr sp deg size p on nonvertex
  have kr := coordinateAnnihilator_rank R
  have du : finrank k U=d+1 := minimalDegree_nonvertex_tangent cl pr sp deg (by omega) (by omega) on nonvertex
  have eq : U=coordinateAnnihilator R := Submodule.eq_of_le_of_finrank_le sub (by omega)
  change x∈U ↔ _
  rw [eq]
  exact characterization x

/-- Complete fibres of inner projection, including points on the
exceptional linear space and all points of its complement. -/
theorem minimalDegree_innerProjection_fibre_at {S : Set (Vec k (n+1))} (cl : closedCone S)
    (pr : (vanishingIdeal k S).IsPrime) (sp : Submodule.span k S=⊤) (deg : coneDegree S d (c+2))
    (size : d+c+1=n) (p : Vec k (n+1)) (on : p∈S) (nonvertex : ∃ x∈S,∃ a : k,x+a • p∉S)
    (T : Vec k (n+1) →ₗ[k] Vec k n) (onto : Function.Surjective T) (ker : T.ker=k ∙ p)
    (y : Vec k n) (hy : y∈zeroLocus k (vanishingIdeal k (T '' S))) :
    let W := (curveConeTangent (vanishingIdeal k S) p).map T
    (y∉W → ∃! x,x∈S ∧ T x=y) ∧ (y∈W → ∀ x∈S,T x=y → ∀ a : k,x+a • p∈S) := by
  let U := curveConeTangent (vanishingIdeal k S) p
  have contains : T.ker≤U := ker ▸ (Submodule.span_singleton_le_iff_mem ..).mpr (conePoint_mem_tangent cl.2 on)
  have tp : T p=0 := LinearMap.mem_ker.mp (ker ▸ Submodule.mem_span_singleton_self p)
  let M (q : coneQuadrics S) := quadricHessian k (n+1) q.val
  have shift (q : coneQuadrics S) (x : Vec k (n+1)) (a : k) :
      eval (x+a • p) q.val=eval x q.val+a*((M q *ᵥ p) ⬝ᵥ x) := by
    rw [quadric_normalIncrement q.property.1,(show q.val.IsHomogeneous 2 from q.property.1).eval_smul,
      show eval p q.val=0 from q.property.2 p on,mul_zero,add_zero,mulVec_smul,smul_dotProduct]
    rfl
  constructor
  · intro outside
    obtain ⟨x,hx⟩ := onto y
    have miss : x∉U := fun h ↦ outside ⟨x,h,hx⟩
    obtain ⟨q,unit⟩ : ∃ q : coneQuadrics S,(M q *ᵥ p) ⬝ᵥ x≠0 := by
      by_contra! zero
      exact miss ((minimalDegree_mem_tangent_iff_quadrics cl pr sp deg size p on nonvertex x).mpr zero)
    let A := (M q *ᵥ p) ⬝ᵥ x
    let b := -(eval x q.val)/A
    let z := x+b • p
    have tz : T z=y := by simp [z,tp,hx]
    have root : eval z q.val=0 := by
      change eval (x+b • p) q.val=0
      rw [shift]
      change eval x q.val+(-(eval x q.val)/A)*A=0
      rw [div_mul_cancel₀ _ (show A≠0 from unit),add_neg_cancel]
    have diag : (M q *ᵥ p) ⬝ᵥ p=0 := (dotProduct_comm ..).trans (((quadricHessian_spec q.property.1).2.2 p).trans
      (by rw [show eval p q.val=0 from q.property.2 p on,mul_zero]))
    have nz : (M q *ᵥ p) ⬝ᵥ z≠0 := by simpa [z,dotProduct_add,dotProduct_smul,diag] using unit
    have inside := quadricInnerProjection_chartLift cl T onto p ker on q (tz ▸ hy) root nz
    refine ⟨z,⟨inside,tz⟩,?_⟩
    rintro w ⟨hw,tw⟩
    have diff : w-z∈T.ker := by rw [LinearMap.mem_ker,map_sub,tw,tz,sub_self]
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (ker ▸ diff)
    have back : z+a • p=w := by rw [eq];abel
    have vanish := shift q z a
    rw [back,root,zero_add,show eval w q.val=0 from q.property.2 w hw] at vanish
    have az := (mul_eq_zero.mp vanish.symm).resolve_right nz
    simpa [az] using back.symm
  · rintro ⟨w,hw,tw⟩ x hx tx a
    have diff : x-w∈T.ker := by rw [LinearMap.mem_ker,map_sub,tx,tw,sub_self]
    have h : x∈U := by simpa only [sub_add_cancel] using U.add_mem (contains diff) hw
    apply (minimalDegree_quadricLocus cl pr sp deg (by omega) _).mpr
    intro q
    rw [shift,(minimalDegree_mem_tangent_iff_quadrics cl pr sp deg size p on nonvertex x).mp h q,
      mul_zero,add_zero]
    exact q.property.2 x hx

end DimensionGrowth
