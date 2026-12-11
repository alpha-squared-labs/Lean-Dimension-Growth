/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySpecializationSingular
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseQuadricIrreducibility
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SingularCurveSections
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.TernaryConic
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import all DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.BirationalPlaneSections

/-! The maximal singular quadric which determines the rational tangent
plane in the ternary block prime selection. -/

public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {m : ℕ}

/-- Away from the tangential subspace, the part of the singular cone
with y nonzero has dimension at most three, and each nonzero binary
coordinate chart has dimension at most m−1. -/
theorem largeTernary_singularOff_dimension (hm : 3≤m) {F : Poly k (m+3)} (hom : F.IsHomogeneous 3)
    (M : Mat k m) (sym : M.IsSymm) (det : M.det≠0) (B : Fin m → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (rank : 2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (form : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t) :
    dimAtMost {z ∈ singularCone F | z (Fin.natAdd m 0)≠0} 3 ∧ ∀ j : Fin 2,
    dimAtMost {z ∈ singularCone F | z (Fin.natAdd m 0)=0 ∧ z (Fin.natAdd m j.succ)≠0} (m-1 : ℕ) := by
  have cx := singularChart_carrier F ▸ Chart.complexity_carrier (singularChart_bounded_general hom.totalDegree_le)
  let Q := quadricZeroCentreRestriction B
  obtain ⟨i,ni⟩ : ∃ i,Q i≠0 := by
    by_contra! all
    have z : Q=0 := funext all
    change 2 ≤ finrank k (Submodule.span k (Set.range Q)) at rank
    rw [z] at rank
    have small : Submodule.span k (Set.range (0 : Fin m → Poly k 2))=⊥ :=
      bot_unique (Submodule.span_le.mpr (by
        intro u hu
        obtain ⟨i,eq⟩ := hu
        exact eq ▸ Submodule.zero_mem _))
    rw [small,finrank_bot] at rank
    omega
  constructor
  · let O : Chart k (m+3) := ⟨[],[X (Fin.natAdd m 0)]⟩
    obtain ⟨_,ob⟩ := O.exists_bound
    let Z := {z ∈ singularCone F | z (Fin.natAdd m 0)≠0}
    have eq : Z=singularCone F∩O.carrier := by ext z; simp [Z,O,Chart.carrier]
    apply incidence_dimension_over_tail Z ⟨_,eq ▸ cx.inter (Chart.complexity_carrier ob)⟩ Set.univ
      (d:=3) (e:=0) (dimAtMost_of_affineDim_le _ (affineDim_univ 3).le) (fun _ _ ↦ Set.mem_univ _)
    intro t
    by_cases y : t 0=0
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x h ↦ h.2 ((Fin.append_right ..).trans y))
    exact dimAtMost_subset (fun _ h ↦ h.1) (largeTernary_singularOpen_fibre hom M sym det B bh c ch form t y)
  · intro j
    let O : Chart k (m+3) := ⟨[X (Fin.natAdd m 0)],[X (Fin.natAdd m j.succ)]⟩
    obtain ⟨_,ob⟩ := O.exists_bound
    let Z := {z ∈ singularCone F | z (Fin.natAdd m 0)=0 ∧ z (Fin.natAdd m j.succ)≠0}
    have eq : Z=singularCone F∩O.carrier := by ext z; simp [Z,O,Chart.carrier];tauto
    let V := {s : Vec k 2 | eval s (Q i)=0}
    have dim : dimAtMost (flagTailLift '' V) 1 := dimAtMost_of_affineDim_le _
      ((linearImage_affineDim_le flagTailLift V).trans (affineDim_le_of_dimAtMost (d:=1) (hypersurface_dimAtMost ni)))
    have tail (t : Vec k 3) (zero : t 0=0) : flagTailLift (Fin.tail t)=t := by
      funext j; cases j using Fin.cases with
      | zero => exact zero.symm
      | succ j => rfl
    have bound := incidence_dimension_over_tail Z ⟨_,eq ▸ cx.inter (Chart.complexity_carrier ob)⟩
      (flagTailLift '' V) (d:=1) (e:=m-2) dim (fun z hz ↦ ?_) (fun t ↦ ?_)
    · rwa [show 1+(m-2)=m-1 by omega] at bound
    · let t := back (m:=m) z
      let x := front (n:=3) z
      have id : Fin.append x t=z := Fin.append_castAdd_natAdd
      have y : t 0=0 := hz.2.1
      have read := largeTernary_tangentialDerivative hom M sym B bh c ch form x t i
      rw [id,show eval z (pderiv (Fin.castAdd 3 i) F)=0 from hz.1.2 _,quadricZeroCentreShift,y,mul_zero,zero_smul,zero_add] at read
      refine ⟨Fin.tail t,?_,tail t y⟩
      change eval (Fin.tail t) (linearPullback flagTailLift (B i))=0
      rw [eval_linearPullback,tail t y]
      exact read.symm
    · by_cases valid : t 0=0 ∧ t j.succ≠0
      · have eqt := tail t valid.1
        have nt : Fin.tail t≠0 := fun h ↦ valid.2 (congrFun h j)
        apply dimAtMost_subset _ (largeTernary_singularBinary_fibre hm M sym det B bh c rank form (Fin.tail t) nt)
        intro x hx
        rw [eqt]
        exact hx.1
      exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x h ↦ valid
        ⟨(Fin.append_right ..).symm.trans h.2.1,fun hz ↦ h.2.2 ((Fin.append_right ..).trans hz)⟩)

/-- In the normalized affine coordinates the transverse quadric itself
is a maximal singular component. Its linear span is the prescribed
tangential space, and the affine singular dimension is m−1. -/
theorem largeTernary_tangentMaximalComponent (hm : 6≤m) {F : Poly k (m+3)} (hom : F.IsHomogeneous 3)
    (M : Mat k m) (sym : M.IsSymm) (det : M.det≠0) (B : Fin m → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (rank : 2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (form : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t) :
    let S := {z : Vec k (m+3) | back (m:=m) z=0}
    let Z := S∩singularCone F
    maxSingularComponent F Z ∧ (Submodule.span k Z : Set (Vec k (m+3)))=S ∧
      affineDim (singularCone F)=↑(m-1 : ℕ) := by
  intro S Z
  obtain ⟨d,rfl⟩ : ∃ d,m=d+2 := ⟨m-2,by omega⟩
  let n := d+2
  let T := {x : Vec k n | eval x (flagFrameQuadric M)=0}
  let q := flagFrameQuadric M
  have qh := flagFrameQuadric_homogeneous M
  have irr : Irreducible q := quadric_irreducible_of_effective qh (by
    rw [flagFrameQuadric_effective M sym,rank_of_det_ne_zero det,Fintype.card_fin]; omega)
  let I := Ideal.span {q}
  have projective := projectiveIdeal_of_irreducibleForm qh irr le_rfl
  have prime : I.IsPrime := projective.2.1
  have ideal : vanishingIdeal k T=I := by
    have pts : zeroLocus k I=T := by ext x; simp [I,T,q,zeroLocus_span,aeval_eq_eval]; rfl
    rw [←pts,IsPrime.vanishingIdeal_zeroLocus]
  have dimT : affineDim T=↑(d+1) := by
    rw [affineDim,ideal]
    exact coneDimension_of_dimDegree I projective (hypersurface_dimDegree qh irr.ne_zero (by decide))
  let L : Vec k n →ₗ[k] Vec k (n+3) :=
    {toFun := fun x ↦ Fin.append x 0
     map_add' := fun x y ↦ funext fun i ↦ Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) i
     map_smul' := fun a x ↦ funext fun i ↦ Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) i}
  let J := LinearMap.funLeft k k (Fin.castAdd 3 : Fin n → Fin (n+3))
  have left (x) : J (L x)=x := funext fun j ↦ Fin.append_left .. 
  have inj : Function.Injective L := Function.LeftInverse.injective left
  have image : L '' T=Z := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨funext (Fin.append_right x 0),(largeTernary_tangentSingular_iff hom M sym B bh c ch form x).mpr ?_⟩
      exact (flagFrameQuadric_eval M x).symm.trans hx
    · rintro ⟨hs,hz⟩
      let x := front (n:=3) z
      have eq : L x=z := by
        change Fin.append x 0=z
        rw [←show back (m:=n) z=0 from hs]
        exact Fin.append_castAdd_natAdd
      refine ⟨x,?_,eq⟩
      exact (flagFrameQuadric_eval M x).trans ((largeTernary_tangentSingular_iff hom M sym B bh c ch form x).mp (show L x∈singularCone F by rw [eq];exact hz))
  have rangeS : (L.range : Set (Vec k (n+3)))=S := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩; exact funext (Fin.append_right x 0)
    · intro hs
      refine ⟨front (n:=3) z,?_⟩
      change Fin.append _ 0=z
      rw [←show back (m:=n) z=0 from hs]
      exact Fin.append_castAdd_natAdd
  have dimZ : affineDim Z=↑(d+1) := image ▸ (linearImage_dimension_of_injective L inj T).trans dimT
  have span : (Submodule.span k Z : Set (Vec k (n+3)))=S := by
    rw [←image,←Submodule.map_span,show Submodule.span k T=⊤ from irreducibleHypersurface_span qh irr le_rfl,
      Submodule.map_top,rangeS]
  have openBounds := largeTernary_singularOff_dimension (by omega) hom M sym det B bh c ch rank form
  let O := {z ∈ singularCone F | z (Fin.natAdd n 0)≠0}
  let A (j : Fin 2) := {z ∈ singularCone F | z (Fin.natAdd n 0)=0 ∧ z (Fin.natAdd n j.succ)≠0}
  have binary : dimAtMost (⋃ j,A j) (d+1 : ℕ) := dimAtMost_iUnion_fin A (fun j ↦ by
    simpa only [show d+2-1=d+1 by omega] using openBounds.2 j)
  have outside : dimAtMost O (d+1 : ℕ) := dimAtMost_of_affineDim_le _
    ((affineDim_le_of_dimAtMost (d:=3) openBounds.1).trans (by exact_mod_cast (show 3≤d+1 by omega)))
  have covered : singularCone F ⊆ Z∪(O∪⋃ j,A j) := by
    intro z hz
    by_cases y : z (Fin.natAdd n 0)=0
    · by_cases ht : back (m:=n) z=0
      · exact Or.inl ⟨ht,hz⟩
      · obtain ⟨j,hj⟩ := Function.ne_iff.mp ht
        cases j using Fin.cases with
        | zero => exact False.elim (hj y)
        | succ j => exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j,hz,y,hj⟩))
    · exact Or.inr (Or.inl ⟨hz,y⟩)
  have dim : affineDim (singularCone F)=↑(d+1) := le_antisymm
    (affineDim_le_of_dimAtMost (dimAtMost_subset covered
      (dimAtMost_union (dimAtMost_of_affineDim_le _ dimZ.le) (dimAtMost_union outside binary))))
    (dimZ ▸ affineDim_mono (Set.inter_subset_right : Z⊆singularCone F))
  have primeZ : (vanishingIdeal k Z).IsPrime := image ▸ linearImage_primeIdeal L T (ideal ▸ prime)
  have descr : Z={z : Vec k (n+3) | z∈L.range ∧ eval z (linearPullback J q)=0} := by
    rw [←image]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨_,rfl⟩,by rw [eval_linearPullback,left];exact hx⟩
    · rintro ⟨⟨x,rfl⟩,zero⟩
      exact ⟨x,by rwa [eval_linearPullback,left] at zero,rfl⟩
  have cone : closedCone Z := by
    rw [descr]
    refine ⟨Set.Subset.antisymm (fun z hz ↦ ?_) (zeroLocus_vanishingIdeal_le _),?_⟩
    · exact ⟨(subspace_zeroLocus L.range).le (fun g hg ↦ hz g fun v hv ↦ hg v hv.1),
        hz _ fun _ hv ↦ hv.2⟩
    · intro a z hz
      exact ⟨L.range.smul_mem a hz.1,by rw [(homogeneous_linearPullback J qh).eval_smul,hz.2,mul_zero]⟩
  exact ⟨⟨cone,primeZ,Set.inter_subset_right,dimZ.trans dim.symm⟩,span,by simpa only [show d+2-1=d+1 by omega] using dim⟩

end DimensionGrowth
