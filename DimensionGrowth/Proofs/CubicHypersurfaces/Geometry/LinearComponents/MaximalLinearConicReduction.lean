/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearRemainingBases
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearBaseLines
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLines

/-! Classification of the full quaternary base and reduction of `Claim.maximalLinearComponent`
to the four-output reduced-plane-conic estimate in original height. -/

public noncomputable section
open Module
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {f : ℕ}

omit [IsAlgClosed k] [CharZero k] in
private theorem conicRank_mono {r s : ℕ} (M : NormalForms k 4 f)
    (le : r≤s) (conic : M.vanishesOnPlaneConic s) : M.vanishesOnPlaneConic r := by
  obtain ⟨L,A,inj,sym,rank,out⟩ := conic
  exact ⟨L,A,inj,sym,le.trans rank,out⟩

/-- The geometric alternatives of the first two paragraphs of the
proof of `Claim.maximalLinearComponent`, including reducible conics and all isolated base points. -/
theorem quaternaryBase_classification (M : NormalForms k 4 f) (four : 4≤f) :
    M.base.Finite ∨ containsPlane M.base ∨ singleLine M.base ∨ lineAndPoints M.base ∨
      (f=4 ∧ twoSkew M.base) ∨ M.vanishesOnPlaneConic 2 := by
  classical
  by_cases finite : M.base.Finite
  · exact Or.inl finite
  by_cases plane : containsPlane M.base
  · exact Or.inr (Or.inl plane)
  by_cases conic : M.vanishesOnPlaneConic 3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (conicRank_mono M (by decide) conic)))))
  obtain ⟨A,rank,cover⟩ := quaternaryBase_finiteLinearCover M four plane conic
  have inside {U} (hu : U∈A) : linearPoints U ⊆ M.base :=
    fun p hp ↦ cover ▸ Set.mem_iUnion₂.mpr ⟨U,hu,hp⟩
  obtain ⟨U,mem,two⟩ : ∃ U∈A,finrank k U=2 := by
    by_contra! small
    apply finite
    rw [cover]
    apply A.finite_toSet.biUnion
    intro U hU
    have cap := rank U hU
    exact (linearPoints_subsingleton_of_small_rank U (by have ne := small U hU;omega)).finite
  right;right
  by_cases others : ∃ V∈A,finrank k V=2 ∧ U≠V
  · obtain ⟨V,v,dim,ne⟩ := others
    right;right
    by_cases disj : U⊓V=⊥
    · have skew : twoSkew M.base := ⟨U,V,two,dim,disj,Set.union_subset (inside mem) (inside v)⟩
      exact Or.inl ⟨(twoSkew_outputBound M skew).antisymm four,skew⟩
    · exact Or.inr (quaternaryBase_intersectingLines M U V two dim ne disj (inside mem) (inside v))
  have off : (M.base \ linearPoints U).Finite := by
    let B := A.erase U
    have fin : (⋃ V∈(B : Set (Submodule k (Vec k 4))),linearPoints V).Finite := B.finite_toSet.biUnion (fun V hv ↦ by
      obtain ⟨ne,v⟩ := Finset.mem_erase.mp (show V∈A.erase U from hv)
      have cap := rank V v
      have notTwo : finrank k V≠2 := fun h ↦ others ⟨V,v,h,ne.symm⟩
      exact (linearPoints_subsingleton_of_small_rank V (by omega)).finite)
    apply fin.subset
    rintro p ⟨hp,out⟩
    obtain ⟨V,v,on⟩ := Set.mem_iUnion₂.mp (cover ▸ hp)
    exact Set.mem_iUnion₂.mpr ⟨V,Finset.mem_erase.mpr ⟨fun eq ↦ out (eq ▸ on),v⟩,on⟩
  by_cases extra : (M.base \ linearPoints U).Nonempty
  · exact Or.inr (Or.inl ⟨U,two,inside mem,off,extra⟩)
  · exact Or.inl ⟨U,two,Set.Subset.antisymm (fun p hp ↦
      Classical.byContradiction (fun h ↦ extra ⟨p,hp,h⟩)) (inside mem)⟩

/-- Relative to the six counting parents, only the four-output reduced
plane conic in `Claim.maximalLinearComponent` needs a new estimate. All five-output cubics,
including those with non-descended maximal linear components, are
already accounted for by those parents. -/
theorem maximalLinearComponent_iff_fourOutputConic
    (small : Claim.basesThroughFive) (finite : Claim.finiteFourNormalBase)
    (plane : Claim.planeInBase) (skew : Claim.skewLinesOrConic)
    (points : Claim.lineAndIsolatedPoints) (line : Claim.singleLineSurfaceImage) :
    Claim.maximalLinearComponent ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 (fun M ↦ M.vanishesOnPlaneConic 2)) := by
  constructor
  · intro claim K _ _ n
    refine (claim K n).monoFamily ?_
    rintro F _ _ ⟨cod,M,model,_⟩
    have rank := BinaryOutputCoordinates.quaternaryNormal_effective_of_singularCodim cod M model
    have size := effective_le_variables F
    exact ⟨by omega,cod,quaternaryNormal_spanCase (by omega) cod M model⟩
  · intro count
    apply (maximalLinearComponent_iff_remainingBases small finite plane skew points line).mpr
    intro K _ _ n
    refine (count K n).monoFamily ?_
    rintro F _ _ ⟨cod,f,M,model,inf,noPlane,noPoints,noLine,outputs⟩
    have four : 4≤f := by rcases outputs with ⟨h,_⟩|⟨h,_⟩ <;> omega
    rcases quaternaryBase_classification M four with bad|bad|bad|bad|⟨size,skew⟩|conic
    · exact (inf bad).elim
    · exact (noPlane bad).elim
    · exact (noLine bad).elim
    · exact (noPoints bad).elim
    · rcases outputs with ⟨_,ns⟩|⟨five,_⟩
      · exact (ns skew).elim
      · omega
    · rcases outputs with ⟨rfl,_⟩|⟨_,nc⟩
      · exact ⟨cod,M,model,conic⟩
      · exact (nc (conicRank_mono M (by decide) conic)).elim

end DimensionGrowth
