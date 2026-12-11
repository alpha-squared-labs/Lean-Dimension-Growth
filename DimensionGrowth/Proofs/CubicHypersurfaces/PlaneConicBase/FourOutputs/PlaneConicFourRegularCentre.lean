/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourExceptionalLevels
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! For the generically finite marked-conic case, a nonzero first centre coordinate and
three-dimensional incidence force the entire two-scalar plane into the exceptional cone. Testing
its two boundary directions gives the joint incidence conditions. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneConicFour
variable {K : Type} [Field K] [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem eval_centreOutput (v w : Vec K 4) (a : Vec K 2) (g : Poly K 4) :
    eval a (aeval (centreOutputPolys v w) g)=eval (centreOutput v w a) g := by
  change aeval (R:=K) a (aeval _ g)=_
  rw [comp_aeval_apply,aeval_eq_eval]
  exact congrArg (fun z : Vec K 4 ↦ eval z g) (funext fun i ↦ centreOutput_eval _ _ i a)

omit [IsAlgClosed K] in
private theorem centreSlice (M : NormalForms K 4 4) (J : Vec K 3 →ₗ[K] Vec K 4)
    (p v : Vec K 4) (S : Set (Vec K (4+2))) (retained : S⊆twoEndpointFiber M p v)
    (off : ∀ z∈S,(back z 0+back z 1) • front z+back z 1 • p∉J.range)
    (a : Vec K 2) {d : ℕ}
    (level : dimAtMost {y | y∉J.range ∧ M.mapValue y=centreOutput v (M.mapValue p) a} d) :
    dimAtMost {x | Fin.append x a∈S} d := by
  let T := {x | Fin.append x a∈S}
  rcases T.eq_empty_or_nonempty with empty|⟨x,hx⟩
  · exact Or.inl empty
  let b := a 0
  let r := a 1
  let s := b+r
  let L := {y | y∉J.range ∧ M.mapValue y=centreOutput v (M.mapValue p) a}
  have tails (x : Vec K 4) : back (Fin.append x a)=a := funext (Fin.append_right x a)
  have heads (x : Vec K 4) : front (Fin.append x a)=x := funext (Fin.append_left x a)
  have ns : s≠0 := by
    have ns := right_ne_zero_of_mul (retained hx).1
    rwa [tails] at ns
  let F (i : Fin 4) : Poly K (4+0) := C s⁻¹*(X (i.castAdd 0)-C (r*p i))
  have sub : T⊆parametrizedImage L F := by
    intro x hx
    have outside := off _ hx
    have point := twoEndpoint_clearedCentre M p v (retained hx)
    rw [heads,tails] at outside point
    refine ⟨s • x+r • p,⟨outside,point⟩,0,funext fun i ↦ ?_⟩
    simp only [F,map_mul,map_sub,eval_C,eval_X,Fin.append_left,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      add_sub_cancel_right,←mul_assoc,inv_mul_cancel₀ ns,one_mul]
  apply dimAtMost_of_affineDim_le _
  exact (affineDim_mono sub).trans ((parametrizedImage_dimension L F).trans (by
    simpa only [Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost level))

private theorem regularCentre_of_separator (M : NormalForms K 4 4) (J : Vec K 3 →ₗ[K] Vec K 4)
    (p v : Vec K 4) (S : Set (Vec K (4+2))) (cx : ∃ b,complexity S b)
    (retained : S⊆twoEndpointFiber M p v)
    (off : ∀ z∈S,(back z 0+back z 1) • front z+back z 1 • p∉J.range)
    (C : Set (Vec K 4)) (levels : ∀ w : Vec K 4,dimAtMost {y | y∉J.range ∧ M.mapValue y=w} 1)
    (finite : ∀ w∉C,dimAtMost {y | y∉J.range ∧ M.mapValue y=w} 0)
    (g : Poly K 4) (van : ∀ w∈C,eval w g=0)
    (nonzero : aeval (centreOutputPolys v (M.mapValue p)) g≠0) :
    dimAtMost S 2 := by
  let G := aeval (centreOutputPolys v (M.mapValue p)) g
  let Q := LinearMap.funLeft K K (Fin.natAdd 4 : Fin 2 → Fin (4+2))
  let A : Chart K 2 := ⟨[G],[]⟩
  let B : Chart K 2 := ⟨[],[G]⟩
  let P := S∩(Q ⁻¹' A.carrier)
  let R := S∩(Q ⁻¹' B.carrier)
  have memA (a : Vec K 2) : a∈A.carrier ↔ eval a G=0 := by simp [A,Chart.carrier]
  have memB (a : Vec K 2) : a∈B.carrier ↔ eval a G≠0 := by simp [B,Chart.carrier]
  have sub : S⊆P∪R := by
    intro z hz
    by_cases eq : eval (Q z) G=0
    · exact Or.inl ⟨hz,(memA _).mpr eq⟩
    · exact Or.inr ⟨hz,(memB _).mpr eq⟩
  obtain ⟨b,cs⟩ := cx
  obtain ⟨bA,cA⟩ := A.exists_bound
  obtain ⟨bB,cB⟩ := B.exists_bound
  have cxP : ∃ b,complexity P b := ⟨_,cs.inter (complexity_linearPullback Q (Chart.complexity_carrier cA))⟩
  have cxR : ∃ b,complexity R b := ⟨_,cs.inter (complexity_linearPullback Q (Chart.complexity_carrier cB))⟩
  apply dimAtMost_subset sub
  apply dimAtMost_union
  · have eqA : A.carrier={a : Vec K 2 | eval a G=0} := Set.ext memA
    have dimA : dimAtMost A.carrier 1 := eqA.symm ▸ hypersurface_dimAtMost (F:=G) (d:=1) nonzero
    apply incidence_dimension_over_tail (d:=1) (e:=1) P cxP A.carrier dimA (fun _ h ↦ h.2)
    intro a
    exact centreSlice M J p v P (fun _ h ↦ retained h.1) (fun z h ↦ off z h.1) a (levels _)
  · apply incidence_dimension_over_tail (d:=2) (e:=0) R cxR Set.univ
      (Or.inr ⟨2,affineDim_univ 2,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
    intro a
    by_cases good : eval a G≠0
    · have out : centreOutput v (M.mapValue p) a∉C := fun inside ↦ good ((eval_centreOutput v (M.mapValue p) a g).trans (van _ inside))
      exact centreSlice M J p v R (fun _ h ↦ retained h.1) (fun z h ↦ off z h.1) a (finite _ out)
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ good ((memB a).mp
        ((show Q (Fin.append x a)=a from funext (Fin.append_right x a)) ▸ hx.2)))

/-- All retained nonzero-centre fibres have dimension at most three,
and that dimension drops to two unless both output parameters are
in the exceptional cone. The original shift and two masks can be
retained throughout by taking their constructible sub-incidence. -/
theorem regularCentreDimensions (M : NormalForms K 4 4) (J : Vec K 3 →ₗ[K] Vec K 4)
    (p v : Vec K 4) (S : Set (Vec K (4+2))) (cx : ∃ b,complexity S b)
    (retained : S⊆twoEndpointFiber M p v)
    (off : ∀ z∈S,(back z 0+back z 1) • front z+back z 1 • p∉J.range)
    (C : Set (Vec K 4)) (cone : closedCone C)
    (levels : ∀ w : Vec K 4,dimAtMost {y | y∉J.range ∧ M.mapValue y=w} 1)
    (finite : ∀ w∉C,dimAtMost {y | y∉J.range ∧ M.mapValue y=w} 0) :
    dimAtMost S 3 ∧ (v∉C ∨ M.mapValue p∉C → dimAtMost S 2) := by
  classical
  constructor
  · apply incidence_dimension_over_tail (d:=2) (e:=1) S cx Set.univ
      (Or.inr ⟨2,affineDim_univ 2,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
    exact fun a ↦ centreSlice M J p v S retained off a (levels _)
  intro outside
  obtain ⟨a,ha⟩ : ∃ a : Vec K 2,centreOutput v (M.mapValue p) a∉C := by
    rcases outside with vOff|pOff
    · refine ⟨![1,0],?_⟩
      have hv : -v∉C := fun hit ↦ vOff (by simpa using cone.2 (-1) (-v) hit)
      simpa [centreOutput] using hv
    · exact ⟨![1,-1],by simpa [centreOutput] using pOff⟩
  have ha' : centreOutput v (M.mapValue p) a∉zeroLocus K (vanishingIdeal K C) := by rwa [cone.1]
  obtain ⟨g,hg,nz⟩ : ∃ g : Poly K 4,g∈vanishingIdeal K C ∧ eval (centreOutput v (M.mapValue p) a) g≠0 :=
    not_forall.mp (show ¬ ∀ g∈vanishingIdeal K C,eval (centreOutput v (M.mapValue p) a) g=0 from ha')
      |>.imp fun g h ↦ not_imp.mp h
  apply regularCentre_of_separator M J p v S cx retained off C levels finite g (fun w hw ↦ hg w hw)
  intro zero
  apply nz
  rw [←eval_centreOutput v (M.mapValue p) a g,zero,map_zero]

end DimensionGrowth.PlaneConicFour
