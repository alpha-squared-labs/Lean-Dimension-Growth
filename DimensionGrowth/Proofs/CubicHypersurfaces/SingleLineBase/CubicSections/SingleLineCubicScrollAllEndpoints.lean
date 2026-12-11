/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollTopSupport
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollTopSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreEndpointStrata
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The remaining zero-displacement-output and proportional strata on the
original cubic-image endpoint incidence. The zero-output displacement requires
two base equations, and every actual output frequency there lies on the given
cubic image, before any dimension restriction. -/
@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth.SingleLineCubicScroll
variable {k : Type} [Field k] [IsAlgClosed k] {M : NormalForms k 4 4}

/-- At zero displacement output, every frequency supporting even one actual
endpoint is a value of the original quadratic map on the algebraic closure. -/
theorem zeroDisplacement_frequency {p v : Vec k 4} (hp : M.mapValue p=0) (hit : (twoEndpointFiber M p v).Nonempty) :
    v∈Set.range M.mapValue := by
  obtain ⟨z,hz⟩ := hit
  let b := back z 0
  let r := back z 1
  let t := (b+r) • front z+r • p
  have live : b+r≠0 := right_ne_zero_of_mul hz.1
  have eq : M.mapValue t=(-(b+r)) • v := by
    have h := twoEndpoint_clearedCentre M p v hz
    rw [neg_smul];simpa only [hp,smul_zero,add_zero,t,b,r] using h
  obtain ⟨s,root⟩ := IsAlgClosed.exists_pow_nat_eq (-(b+r))⁻¹ (by decide : 0<2)
  refine ⟨s • t,?_⟩
  have hom : M.mapValue (s • t)=s^2 • M.mapValue t := funext fun i ↦ (M.quadratic i).eval_smul s t
  rw [hom,eq,root,inv_smul_smul₀ (neg_ne_zero.mpr live)]

/-- Three conditions for all nonempty original endpoint fibres over the
zero-output displacement plane, including the zero frequency. -/
theorem zeroDisplacement_codim (shape : M.singleLineCubicImage) :
    codimAtLeast {z : Vec k 8 | M.mapValue (front (n:=4) z)=0 ∧ (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z)).Nonempty} 3 := by
  obtain ⟨V,dim,base⟩ := normalForms_singleLine_zeroFiber M shape.1.1
  obtain ⟨P,_,irr,ideal⟩ := shape.2
  have rel : aeval M.outputs P=0 := by
    change P∈RingHom.ker (aeval (R:=k) M.outputs).toRingHom;rw [ideal];exact Ideal.subset_span (Set.mem_singleton _)
  have van (w) (hw : w∈Set.range M.mapValue) : eval w P=0 := by
    obtain ⟨x,rfl⟩ := hw
    have h := congrArg (aeval (R:=k) x) rel
    rwa [comp_aeval_apply,map_zero] at h
  obtain ⟨eqs,_,read⟩ := subspace_linearEquations V
  let A : Chart k 4 := ⟨eqs,[]⟩
  let B : Chart k 4 := ⟨[P],[]⟩
  have av : A.carrier=(V : Set _) := by rw [←read,zeroLocus_span];ext x;simp [A,Chart.carrier]
  have rank : dimAtMost A.carrier 2 := by rw [av];exact Or.inr ⟨2,(subspace_affineDim V).trans (by rw [dim]),le_rfl⟩
  have surf : dimAtMost B.carrier 3 := dimAtMost_subset (fun x hx ↦ hx.1 P (by simp [B])) (hypersurface_dimAtMost irr.ne_zero)
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=5) (dimAtMost_subset ?_ (A.product_dimension B rank surf))⟩
  intro z hz
  apply (A.product_mem B z).mpr
  refine ⟨?_,?_⟩
  · rw [av,←base];exact hz.1
  · have eq : back (m:=4) (n:=4) z∈B.carrier ↔ eval (back (m:=4) (n:=4) z) P=0 := by simp [B,Chart.carrier]
    exact eq.mpr (van _ (zeroDisplacement_frequency hz.1 hz.2))

theorem endpointDimension [NeZero (2:k)] (shape : M.singleLineCubicImage) (p v : Vec k 4) :
    dimAtMost (twoEndpointFiber M p v) 3 ∧ (M.mapValue p=0 → zeroCentreEndpointFiber M p v=∅) := by
  obtain ⟨D⟩ := frame_of_cubicImage M shape
  exact quaternaryEndpoints_singleLine M shape.1.1 D.nonzeroLevel_dimension p v

private def dependentPairs (M : NormalForms k 4 4) : Set (Vec k 8) :=
  {z | M.mapValue (front (n:=4) z)=0 ∧ (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z)).Nonempty} ∪
    {z | ∃ a : k,back (m:=4) z=a • M.mapValue (front (n:=4) z)}

private theorem dependent_codim (shape : M.singleLineCubicImage) : codimAtLeast (dependentPairs M) 3 :=
  codimAtLeast_union (zeroDisplacement_codim shape) (trilinear_proportional_codim M)

omit [IsAlgClosed k] in
private theorem nonempty_of_large {n : ℕ} {S : Set (Vec k n)} (large : 3≤affineDim S) : S.Nonempty := by
  by_contra emp
  rw [Set.not_nonempty_iff_eq_empty.mp emp,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at large
  exact (by decide : ¬(3 : WithBot ℕ∞)≤⊥) large

/-- The locus of three-dimensional fibres has codimension at least two in
the original eight displacement and output coordinates, for all parameters. -/
theorem largeEndpoints_codim [NeZero (2:k)] (shape : M.singleLineCubicImage) :
    codimAtLeast {z : Vec k 8 | 3≤affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z))} 2 := by
  obtain ⟨D⟩ := frame_of_cubicImage M shape
  obtain ⟨E,de,lines⟩ := D.endpointPencils
  have bad := codimAtLeast_union de (dependent_codim shape)
  apply codim_subset _ (codimAtLeast_union (codim_subset Set.Subset.rfl bad (by decide : 2≤3)) D.rulingPair_codim) le_rfl
  intro z high
  let p : Vec k 4 := front (n:=4) z
  let v : Vec k 4 := back (m:=4) z
  have app : Fin.append p v=z := Fin.append_castAdd_natAdd
  by_cases ez : z∈E
  · exact Or.inl (Or.inl ez)
  by_cases zero : M.mapValue p=0
  · exact Or.inl (Or.inr (Or.inl ⟨zero,nonempty_of_large high⟩))
  by_cases prop : v∈k ∙ M.mapValue p
  · obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp prop
    exact Or.inl (Or.inr (Or.inr ⟨a,eq.symm⟩))
  obtain ⟨l,line⟩ := lines p v zero prop (app ▸ ez) high
  have h : M.mapValue p∈(D.rulingMap l.rep).range := line ▸ Submodule.subset_span (by simp)
  have j : v∈(D.rulingMap l.rep).range := line ▸ Submodule.subset_span (by simp)
  exact Or.inr ⟨zero,l.rep,h,j⟩

/-- The exceptional base costs three conditions. On all other parameters,
every three-dimensional component of every retained original mask has four
independent Fourier directions. -/
theorem topDirections [NeZero (2:k)] (three : (3:k)≠0) (shape : M.singleLineCubicImage) :
    ∃ Z : Set (Vec k 8),codimAtLeast Z 3 ∧ ∀ (p v : Vec k 4),Fin.append p v∉Z →
    ∀ S C : Set (Vec k 6),S⊆twoEndpointFiber M p v → topComponent S C 3 →
      4≤finrank k (outputDirections (segreEndpointCoefficients M p) C) := by
  obtain ⟨_,E,_,dim,apply⟩ := independentTopSupport three shape
  refine ⟨E∪dependentPairs M,codimAtLeast_union dim (dependent_codim shape),?_⟩
  intro p v off S C sub top
  have ne := nonempty_of_large (top_dimension sub top)
  have a : front (n:=4) (Fin.append p v)=p := funext (Fin.append_left p v)
  have b : back (m:=4) (Fin.append p v)=v := funext (Fin.append_right p v)
  have nz : M.mapValue p≠0 := by
    intro z;apply off;apply Or.inr;apply Or.inl
    change _=0 ∧ _;rw [a,b];exact ⟨z,ne⟩
  have ind : v∉k ∙ M.mapValue p := by
    intro prop;obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp prop
    apply off;apply Or.inr;apply Or.inr
    exact ⟨s,by rw [a,b];exact eq.symm⟩
  exact (apply p v nz ind S C sub top).2 (fun h ↦ off (Or.inl h))

end DimensionGrowth.SingleLineCubicScroll
