/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseFiniteFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SevenOutputs.SevenOutputNonzeroCentreComplexity
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection

/-! The original two scalar coordinates, translated centre and twists
on the nonzero-centre incidence in the count with a plane in the base. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {t : ℕ} (M : NormalForms k t t)
    (Y : Dual k (Vec k t)) (e : Vec k t ≃ₗ[k] Vec k t) (form : ∀ x,M.mapValue x=Y x • e x)

include Y e form

private theorem planeBase_output_zero (x : Vec k t) : M.mapValue x=0 ↔ Y x=0 := by
  rw [form,smul_eq_zero]
  exact ⟨fun h ↦ h.elim id (fun hz ↦ by rw [e.map_eq_zero_iff.mp hz,map_zero]),Or.inl⟩

/-- On the actual two-endpoint incidence, the polynomial cut for a
nonzero centre says exactly that the marked barycentre lies off its
hyperplane, in the original coordinates. -/
theorem planeBase_nonzeroCentreMask (p v : Vec k t) {z : Vec k (t+2)}
    (on : z∈twoEndpointFiber M p v) :
    z∈nonzeroCentreEndpointFiber M p v ↔
      Y (front z+((back z 1)/(back z 0+back z 1)) • p)≠0 := by
  let b := (back z : Vec k 2) 0
  let r := (back z : Vec k 2) 1
  let σ := b+r
  have unit : σ≠0 := right_ne_zero_of_mul on.1
  have scale : σ • front z+r • p=σ • (front z+(r/σ) • p) := by
    rw [smul_add,smul_smul,show σ*(r/σ)=r by field_simp]
  have eq := twoEndpoint_clearedCentre M p v on
  change M.mapValue (σ • front z+r • p)=-(σ • v+(b*r) • M.mapValue p) at eq
  have same : σ • v+(b*r) • M.mapValue p=0 ↔ Y (front z+(r/σ) • p)=0 := by
    rw [←neg_eq_zero,←eq,planeBase_output_zero M Y e form,scale,map_smul,smul_eq_mul,mul_eq_zero]
    simp only [unit,false_or]
  exact ⟨fun hit ↦ (not_congr same).mp hit.2,fun openY ↦ ⟨on,(not_congr same).mpr openY⟩⟩

/-- At a fixed scalar pair, at most two ground-field points occur.
This also applies in an algebraic closure, with the very same scalars. -/
theorem planeBase_nonzeroCentreScalarFibre (p v : Vec k t) (b r : k) :
    let X := {x : Vec k t | Fin.append x ![b,r]∈nonzeroCentreEndpointFiber M p v}
    X.Finite ∧ X.ncard≤2 := by
  classical
  intro X
  rcases X.eq_empty_or_nonempty with empty|⟨x₀,base⟩
  · simp [empty]
  let σ := b+r
  let E (x : Vec k t) := σ • x+r • p
  let w := -(σ • v+(b*r) • M.mapValue p)
  have atCentre (x : Vec k t) (inside : x∈X) : M.mapValue (E x)=w ∧ w≠0 ∧ σ≠0 := by
    have head : front (Fin.append x ![b,r])=x := funext (Fin.append_left _ _)
    have tailEq : back (Fin.append x ![b,r])=![b,r] := funext (Fin.append_right _ _)
    have cleared := twoEndpoint_clearedCentre M p v inside.1
    have cut := inside.2
    have good := right_ne_zero_of_mul inside.1.1
    change M.mapValue ((_+_) • front (Fin.append x ![b,r])+_ • p)=_ at cleared
    simp only [head,tailEq,Matrix.cons_val_zero,Matrix.cons_val_one] at cleared cut good
    exact ⟨cleared,neg_ne_zero.mpr cut,good⟩
  have atBase := atCentre x₀ base
  have live (x) (hx : x∈X) : Y (E x)≠0 :=
    fun zero ↦ (atCentre x hx).2.1 ((atCentre x hx).1.symm.trans ((planeBase_output_zero M Y e form _).mpr zero))
  let x₁ := σ⁻¹ • (-(E x₀)-r • p)
  have inside : X⊆({x₀,x₁} : Set (Vec k t)) := by
    intro x hx
    have same : Y (E x) • e (E x)=Y (E x₀) • e (E x₀) := by rw [←form,←form,(atCentre x hx).1,atBase.1]
    rcases planeBase_openFibre_pair Y e (live x hx) same with first|second
    · exact Or.inl (smul_right_injective (Vec k t) atBase.2.2 (add_right_cancel first))
    · have eq : σ • x= -(E x₀)-r • p := eq_sub_of_add_eq second
      exact Or.inr (by change x=x₁;dsimp [x₁];rw [←eq,smul_smul,inv_mul_cancel₀ atBase.2.2,one_smul])
  exact ⟨(Set.toFinite _).subset inside,(Set.ncard_le_ncard inside (Set.toFinite _)).trans (by simpa using Set.ncard_insert_le x₀ ({x₁}:Set (Vec k t)))⟩

/-- The actual two-endpoint incidence has dimension at most two; its
endpoint twist map is injective even over an algebraic closure. -/
theorem planeBase_nonzeroCentreGeometry [IsAlgClosed k] (p v : Vec k t) :
    dimAtMost (nonzeroCentreEndpointFiber M p v) 2 ∧
      Set.InjOn (fun z : Vec k (t+2) ↦ (back z 1 • M.mapValue (front z+p),front z))
        (nonzeroCentreEndpointFiber M p v) := by
  refine ⟨nonzeroCentre_dimension_of_levels M 0 (fun w hw ↦ ?_) p v,(twoEndpointFiber_injOn M p v).mono (fun _ hx ↦ hx.1)⟩
  apply dimAtMost_zero_of_finite
  apply (planeBase_openFibre_finite Y e w).subset
  intro a ha
  have out : M.mapValue a=w := ha
  exact ⟨fun zero ↦ hw (out.symm.trans ((planeBase_output_zero M Y e form a).mpr zero)),(form a).symm.trans out⟩

end DimensionGrowth
