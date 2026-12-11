/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The zero translated quadratic level of the two-endpoint incidence.
All base conditions are in the original displacement and output pair. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {t f : ℕ}

def zeroCentreEndpointFiber (M : NormalForms k t f) (p : Vec k t) (v : Vec k f) :
    Set (Vec k (t+2)) :=
  {z ∈ twoEndpointFiber M p v | let b := back z 0; let r := back z 1
    (b+r) • v + (b*r) • M.mapValue p = 0}

theorem twoEndpointFiber_splitCentre (M : NormalForms k t f) (p : Vec k t) (v : Vec k f) :
    twoEndpointFiber M p v = nonzeroCentreEndpointFiber M p v ∪ zeroCentreEndpointFiber M p v := by
  classical
  ext z
  simp only [nonzeroCentreEndpointFiber,zeroCentreEndpointFiber,Set.mem_union,Set.mem_ofPred_eq]
  tauto

/-- The denominator-free translated centre is a quadratic zero on the
zero-output branch, in every characteristic. -/
theorem zeroCentre_clearedValue (M : NormalForms k t f) (p : Vec k t) (v : Vec k f)
    {z} (hz : z ∈ zeroCentreEndpointFiber M p v) :
    let b := back z 0; let r := back z 1
    M.mapValue ((b+r) • front z + r • p) = 0 := by
  change M.mapValue _ = 0
  rw [twoEndpoint_clearedCentre M p v hz.1,hz.2,neg_zero]

/-- The value of U is recovered before passing to the scalar plane. -/
theorem zeroCentre_proportional (M : NormalForms k t f) (p : Vec k t) (v : Vec k f)
    {z} (hz : z ∈ zeroCentreEndpointFiber M p v) :
    let b := back z 0; let r := back z 1
    v = (-(b*r/(b+r))) • M.mapValue p := by
  intro b r
  have hs : b+r ≠ 0 := right_ne_zero_of_mul hz.1.1
  funext i
  have eq := congrFun hz.2 i
  change (b+r)*v i+b*r*M.mapValue p i = 0 at eq
  change v i = -(b*r/(b+r))*M.mapValue p i
  field_simp [hs]
  linear_combination eq

/-- A zero centre forces v into the scalar multiples of H(p), including
when H(p) vanishes. This costs f-1 conditions in the original parameters. -/
theorem zeroCentre_occurrence_codim [Infinite k] (M : NormalForms k t f) :
    codimAtLeast {z : Vec k (t+f) | (zeroCentreEndpointFiber M (front z) (back z)).Nonempty} (f-1) := by
  classical
  let S := {z : Vec k (t+f) | (zeroCentreEndpointFiber M (front z) (back z)).Nonempty}
  by_cases hf : f = 0
  · subst f
    exact Or.inr ⟨by omega,by simpa only [Nat.zero_sub,Nat.sub_zero] using
      (affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ (t+0))⟩
  let G : Fin (t+f) → Poly k (t+1) := Fin.append (fun i ↦ X (i.castAdd 1))
    (fun i ↦ X ((0:Fin 1).natAdd t)*rename (Fin.castAdd 1) (M.outputs i))
  have sub : S ⊆ parametrizedImage Set.univ G := by
    rintro z ⟨w,hw⟩
    let b := back w 0
    let r := back w 1
    let a := -(b*r/(b+r))
    have eq : (back z : Vec k f) = a • M.mapValue (front z) := zeroCentre_proportional M _ _ hw
    refine ⟨front z,Set.mem_univ _,fun _ ↦ a,?_⟩
    funext i
    cases i using Fin.addCases with
    | left i => simp [G,front]
    | right i =>
      change eval _ (G (i.natAdd t)) = back z i
      rw [eq]
      simp [G,eval_rename,Function.comp_def,NormalForms.mapValue]
  refine Or.inr ⟨by omega,(affineDim_mono sub).trans ((parametrizedImage_dimension Set.univ G).trans ?_)⟩
  rw [affineDim_univ,show t+f-(f-1) = t+1 by omega,Nat.cast_add,Nat.cast_one]

/-- Restrict the zero-centre bound to points with nonzero displacement output. -/
theorem zeroCentre_nonzeroDisplacement_codim [Infinite k] (M : NormalForms k t f) :
    codimAtLeast {z : Vec k (t+f) | M.mapValue (front z) ≠ 0 ∧
      (zeroCentreEndpointFiber M (front z) (back z)).Nonempty} (f-1) := by
  let S := {z : Vec k (t+f) | (zeroCentreEndpointFiber M (front z) (back z)).Nonempty}
  have sub : {z : Vec k (t+f) | M.mapValue (front z) ≠ 0 ∧
      (zeroCentreEndpointFiber M (front z) (back z)).Nonempty} ⊆ S := fun _ hz ↦ hz.2
  rcases zeroCentre_occurrence_codim M with empty | ⟨le,hd⟩
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ sub))
  · exact Or.inr ⟨le,(affineDim_mono sub).trans hd⟩

def zeroCentreScalarCurve (u : k) : Set (Vec k 2) :=
  {a | a 0*a 1 = u*(a 0+a 1)}

/-- The cleared equation of fixed U is a proper plane curve even at U=0. -/
theorem zeroCentreScalarCurve_dimAtMost [Infinite k] (u : k) :
    dimAtMost (zeroCentreScalarCurve u) 1 := by
  let P : Poly k 2 := X 0*X 1-C u*(X 0+X 1)
  have nz : P ≠ 0 := by
    intro h
    have h0 := congrArg (eval (![0,1]: Vec k 2)) h
    have h1 := congrArg (eval (![1,1]: Vec k 2)) h
    simp [P] at h0
    simp [P,h0] at h1
  apply dimAtMost_subset (T := {a | eval a P = 0}) _ (hypersurface_dimAtMost nz)
  intro a ha
  simpa only [zeroCentreScalarCurve,P,map_sub,map_mul,map_add,eval_X,eval_C,Set.mem_ofPred_eq,sub_eq_zero] using ha

/-- A nonzero H(p) fixes U for the entire zero-centre fibre, including
all of its components. -/
theorem zeroCentre_uniqueScalar (M : NormalForms k t f) (p : Vec k t) (v : Vec k f)
    (hp : M.mapValue p ≠ 0) {x z} (hx : x ∈ zeroCentreEndpointFiber M p v) (hz : z ∈ zeroCentreEndpointFiber M p v) :
    let b := back x 0; let r := back x 1
    back z ∈ zeroCentreScalarCurve (b*r/(b+r)) := by
  intro b r
  have eq := (zeroCentre_proportional M p v hz).symm.trans (zeroCentre_proportional M p v hx)
  have diff := neg_injective (smul_left_injective k hp eq)
  exact (div_eq_iff (right_ne_zero_of_mul hz.1.1)).mp diff

end DimensionGrowth
