/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineBinaryPolarImages
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTernaryDiscriminant
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRootClassCount
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareFibreRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalClassCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal

/-! Count the occupied original classes whose actual differences have binary
polars. The representatives are charged to the enclosing singular space. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

@[expose] def polarClassPointsIn {k : Type} [Field k] {n : ℕ}
    (S V : Submodule k (Vec k n)) (X : Set (Vec k n)) : Set (Vec k n) :=
  {p∈X | quotientFibreSpan S X p≤V}

/-- If every low Hessian on S lies in one of two subspaces, each occupied
class either has a regular difference span or has all differences in a single
one of these two subspaces. -/
theorem polarClasses_twoSubspaces {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (S V W : Submodule k (Vec k n)) (X : Set (Vec k n))
    (low : ∀ h∈S,(hessian F h).rank≤2 → h∈V ∨ h∈W) :
    X⊆regularPolarClassPoints F S X ∪ polarClassPointsIn S V X ∪ polarClassPointsIn S W X := by
  intro p hp
  by_cases reg : p∈regularPolarClassPoints F S X
  · exact Or.inl (Or.inl reg)
  let U := quotientFibreSpan S X p
  have sub : U≤S := Submodule.span_le.mpr (by
    rintro _ ⟨x,⟨_,same⟩,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ (x-p)=0
    rw [map_sub,same,sub_self])
  have cover : (U:Set _)⊆(V:Set _)∪(W:Set _) := fun h hh ↦
    low h (sub hh) (by by_contra! high;exact reg ⟨hp,h,hh,high⟩)
  rcases AddSubgroupClass.subset_union.mp cover with left | right
  · exact Or.inl (Or.inr ⟨hp,left⟩)
  · exact Or.inr ⟨hp,right⟩

/-- For a fixed original singular space S only its height enters the
representative count. Its possibly much higher subspace V is used solely for
the actual short-difference lattice. -/
theorem binaryRadical_classPoints (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0<n)
    (D η : ℝ) (one : 1≤D) (pos : 0<η) :
    ∃ C>(0:ℝ),∀ (F : Poly K n) (S V T : Submodule K (Vec K n)) (a b : Vec K n)
      (B : ℝ) (X : Set (Vec K n)),
      geoForm 3 F → singularCodim F 3 → 2≤B → shortFree F B → X⊆zeroBox F B →
      (S:Set _)⊆singularCone F → 2≤finrank K S → planeHeight S≤D*B^(finrank K S-2) →
      V≤S → V≤pencilTangentRadical F T → finrank K T+2=n →
      (dotProductEquiv K _ a).ker⊓(dotProductEquiv K _ b).ker=T →
      Height.mulHeight a≤D*B^D → Height.mulHeight b≤D*B^D → coeffHeight F≤D*B^D →
      CardBound (polarClassPointsIn S V X) (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨c,hc,images⟩ := binaryRadical_actualPolarImage K n hn D η one pos
  obtain ⟨i,hi,reps⟩ := pencilRoot_singletons K n D η one pos
  obtain ⟨g,hg,differences⟩ := shortPolarClassDifferences_of_injectiveSubsets latticeMinima K n i c η hi hc
  refine ⟨g,hg,?_⟩
  intro F S V T a b B X geo cod big free box sing rank price sub radical td joint ah bh fh
  have bo : 1≤B := by linarith
  let Y := polarClassPointsIn S V X
  apply differences F S V B Y (fun h ↦ h∉vertex F) geo.1 bo free sing sub (fun _ hp ↦ box hp.1)
  · intro E inside inj
    exact reps S B E bo rank price (fun _ he ↦ (box (inside he).1).1) inj
  · intro x hx y hy same nv
    refine ⟨hy.2 (Submodule.subset_span ⟨x,⟨hx.1,?_⟩,rfl⟩),nv⟩
    apply sub_eq_zero.mp
    rw [←map_sub]
    exact (Submodule.Quotient.mk_eq_zero S).mpr same
  · intro h hv short nv
    exact (images F T V a b h B geo cod big fh joint td ah bh radical hv nv short).subset
      (Set.image_mono (fun _ hx ↦ ⟨box hx.1.1,hx.2⟩))

end DimensionGrowth
