/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollRulings
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollLevels
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollDoubleRuling
import all DimensionGrowth.Statements.Local
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOutputLine
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreOutputDescent
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus

/-! At an actual three-dimensional endpoint fibre, an independent
output pencil on the cubic image is a ruling except over a joint
displacement-frequency locus of codimension at least three. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
variable {k : Type} [Field k] [IsAlgClosed k] {M : NormalForms k 4 4}

/-- The entire affine pencil, including excluded scalar ratios, lies in the
actual image closure whenever a nonopposite fibre has dimension at least three. -/
theorem endpointPencil_in_closure
    (levels : ∀ y≠0,affineDim (M.fiber y)≤1) (p v : Vec k 4)
    (large : 3≤affineDim (twoEndpointFiber M p v)) (s a : k) :
    s • v+a • M.mapValue p∈zeroLocus k (vanishingIdeal k (Set.range M.mapValue)) := by
  rcases (zeroCentreEndpointFiber M p v).eq_empty_or_nonempty with empty|⟨z,hz⟩
  · rw [twoEndpointFiber_splitCentre,empty,Set.union_empty] at large
    obtain ⟨b,r,sum,prod⟩ := prescribedCentreScalars s a
    have centre : centreOutput v (M.mapValue p) ![b,r]=s • v+a • M.mapValue p := by
      simp only [centreOutput,Matrix.cons_val_zero,Matrix.cons_val_one,neg_add_rev,←neg_smul,sum,prod,add_comm]
    rw [←centre];intro g hg
    have van (y) (hy : y∈exceptionalOutputCone M) : eval y g=0 := by
      apply hy g
      rintro w (rfl|⟨⟨u,root⟩,_⟩)
      · have at0 : M.mapValue 0=0 := by
          funext i;change eval 0 (M.outputs i)=0;rw [eval_zero];exact (M.quadratic i).coeff_eq_zero (by simp)
        exact hg 0 ⟨0,at0⟩
      · exact hg w ⟨u,root⟩
    let G := aeval (centreOutputPolys v (M.mapValue p)) g
    have zero : G=0 := by
      by_contra nz
      exact (by decide : ¬(3:WithBot ℕ∞)≤2) (large.trans (affineDim_le_of_dimAtMost (d:=2)
        (centre_small_of_separator M levels p v g van nz)))
    have ev : eval ![b,r] G=eval (centreOutput v (M.mapValue p) ![b,r]) g := by
      change aeval (R:=k) ![b,r] (aeval _ g)=_
      rw [comp_aeval_apply,aeval_eq_eval]
      exact congrArg (fun x : Vec k 4 ↦ eval x g) (funext fun i ↦ centreOutput_eval _ _ i _)
    change eval _ g=0
    rw [←ev,zero,map_zero]
  · let c := -(back z 0*back z 1/(back z 0+back z 1))
    have prop : v=c • M.mapValue p := zeroCentre_proportional M p v hz
    obtain ⟨r,eq⟩ := IsAlgClosed.exists_pow_nat_eq (s*c+a) (by decide : 0<2)
    apply zeroLocus_vanishingIdeal_le
    exact ⟨r • p,by rw [prop,smul_smul,←add_smul,←eq];exact funext fun i ↦ (M.quadratic i).eval_smul r p⟩

private theorem planePairs_dimension (M : NormalForms k 4 4) (W : Submodule k (Vec k 4))
    (two : finrank k W=2) :
    dimAtMost {z : Vec k 8 | M.mapValue (front (n:=4) z)∈W ∧ back (m:=4) z∈W} 5 := by
  have proper : W≠⊤ := fun eq ↦ by rw [eq,finrank_top,finrank_fin_fun] at two;omega
  obtain ⟨f,nf,ann⟩ := W.exists_le_ker_of_lt_top proper.lt_top
  let Q := aeval (R:=k) M.outputs (functionalPolynomial f)
  have ev (x) : eval x Q=f (M.mapValue x) := by
    change aeval (R:=k) x (aeval _ _)=_
    rw [comp_aeval_apply,aeval_eq_eval,eval_functionalPolynomial];rfl
  have nz : Q≠0 := by
    intro zero
    have cover : Submodule.span k (Set.range M.mapValue)≤f.ker := Submodule.span_le.mpr (by
      rintro _ ⟨x,rfl⟩;exact (ev x).symm.trans (zero ▸ map_zero _))
    rw [normalQuadrics_spanValues] at cover
    exact nf (LinearMap.ker_eq_top.mp (top_unique cover))
  obtain ⟨forms,_,locus⟩ := subspace_linearEquations W
  let A : Chart k 4 := ⟨[Q],[]⟩
  let V : Chart k 4 := ⟨forms,[]⟩
  have readW : V.carrier=(W : Set (Vec k 4)) := by
    rw [←locus,zeroLocus_span]
    ext x;simp [V,Chart.carrier]
  have cap : dimAtMost A.carrier 3 := dimAtMost_subset (fun x hx ↦ hx.1 Q (by simp [A])) (hypersurface_dimAtMost nz)
  have plane : dimAtMost V.carrier 2 := by
    rw [readW];exact dimAtMost_of_affineDim_le _ (by rw [subspace_affineDim,two])
  apply dimAtMost_subset _ (A.product_dimension V cap plane)
  rintro z ⟨on,mem⟩
  apply (A.product_mem V z).mpr
  refine ⟨?_,readW.symm ▸ mem⟩
  have hz : eval (front (n:=4) z) Q=0 := (ev _).trans (ann on)
  have readA (t : Vec k 4) : t∈A.carrier ↔ eval t Q=0 := by simp [A,Chart.carrier]
  exact (readA (front (n:=4) z)).mpr hz

private theorem finitePlanePairs_dimension (M : NormalForms k 4 4) (E : Finset (Submodule k (Vec k 4))) :
    dimAtMost {z : Vec k 8 | ∃ W∈E,finrank k W=2 ∧ M.mapValue (front (n:=4) z)∈W ∧ back (m:=4) z∈W} 5 := by
  classical
  induction E using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert W E new ih =>
    by_cases dim : finrank k W=2
    · apply dimAtMost_subset _ (dimAtMost_union (planePairs_dimension M W dim) ih)
      rintro z ⟨V,mem,h⟩
      rcases Finset.mem_insert.mp mem with rfl|old
      · exact Or.inl h.2
      · exact Or.inr ⟨V,old,h⟩
    apply dimAtMost_subset _ ih
    rintro z ⟨V,mem,h⟩
    rcases Finset.mem_insert.mp mem with rfl|old
    · exact (dim h.1).elim
    · exact ⟨V,old,h⟩

/-- The two transverse exceptions from the projective line classification
cost three joint conditions in the parameters of the original endpoint sum. -/
theorem Frame.endpointPencils (D : Frame M) :
    ∃ Z : Set (Vec k 8),codimAtLeast Z 3 ∧ ∀ p v : Vec k 4,
      M.mapValue p≠0 → v∉k ∙ M.mapValue p → Fin.append p v∉Z →
      3≤affineDim (twoEndpointFiber M p v) →
      ∃ γ : Point k 2,Submodule.span k ({v,M.mapValue p} : Set (Vec k 4))=(D.rulingMap γ.rep).range := by
  classical
  obtain ⟨E,_,lines⟩ := D.imageLines
  let Z := {z : Vec k 8 | ∃ W∈E,finrank k W=2 ∧ M.mapValue (front (n:=4) z)∈W ∧ back (m:=4) z∈W}
  refine ⟨Z,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (finitePlanePairs_dimension M E)⟩,?_⟩
  have levels := D.nonzeroLevel_dimension
  intro p v ny independent off high
  let W := Submodule.span k ({v,M.mapValue p} : Set (Vec k 4))
  have li : LinearIndependent k ![v,M.mapValue p] := linearIndependent_fin2.mpr
    ⟨ny,fun a eq ↦ independent (Submodule.mem_span_singleton.mpr ⟨a,eq⟩)⟩
  have pair : Set.range ![v,M.mapValue p]=({v,M.mapValue p} : Set (Vec k 4)) := by
    ext w
    constructor
    · rintro ⟨i,rfl⟩;fin_cases i <;> simp
    intro h
    rcases (show w=v ∨ w=M.mapValue p by simpa using h) with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  have two : finrank k W=2 := by
    change finrank k (Submodule.span k {v,M.mapValue p})=2
    rw [←pair,finrank_span_eq_card li,Fintype.card_fin]
  have sub : (W : Set _)⊆zeroLocus k (vanishingIdeal k (Set.range M.mapValue)) := by
    intro x hx
    obtain ⟨s,a,rfl⟩ := Submodule.mem_span_pair.mp hx
    exact endpointPencil_in_closure levels p v high s a
  rcases lines W two sub with mem|ruling
  · apply False.elim (off ?_)
    refine ⟨W,mem,two,?_,?_⟩
    · rw [show front (n:=4) (Fin.append p v)=p from funext (Fin.append_left p v)]
      exact Submodule.subset_span (by simp)
    · rw [show back (m:=4) (Fin.append p v)=v from funext (Fin.append_right p v)]
      exact Submodule.subset_span (by simp)
  · exact ruling

/-- Directly on the cubic-image presentation, the only independent
three-dimensional pencils outside a codimension-three set are ruling lines. -/
theorem endpointPencils [NeZero (2:k)] (shape : M.singleLineCubicImage) :
    ∃ (D : Frame M) (Z : Set (Vec k 8)),codimAtLeast Z 3 ∧ ∀ p v : Vec k 4,
      M.mapValue p≠0 → v∉k ∙ M.mapValue p → Fin.append p v∉Z →
      3≤affineDim (twoEndpointFiber M p v) →
      ∃ γ : Point k 2,Submodule.span k ({v,M.mapValue p} : Set (Vec k 4))=(D.rulingMap γ.rep).range := by
  obtain ⟨D⟩ := frame_of_cubicImage M shape
  exact ⟨D,D.endpointPencils⟩

end DimensionGrowth.SingleLineCubicScroll
