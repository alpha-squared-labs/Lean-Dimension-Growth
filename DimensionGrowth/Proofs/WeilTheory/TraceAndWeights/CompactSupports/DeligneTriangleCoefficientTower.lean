/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneTriangleFrobeniusSpectra

/-! The connecting arrows of a tower of localization triangles carry the
coefficient reductions as well as all three exactness relations. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category* C] [Abelian C] (T : ℕᵒᵖ ⥤ Triangle (DerivedCategory C))
abbrev triangleTowerOpen (i : ℤ) := T ⋙ Triangle.π₁ ⋙ DerivedCategory.homologyFunctor C i
abbrev triangleTowerWhole (i : ℤ) := T ⋙ Triangle.π₂ ⋙ DerivedCategory.homologyFunctor C i
abbrev triangleTowerClosed (i : ℤ) := T ⋙ Triangle.π₃ ⋙ DerivedCategory.homologyFunctor C i

def triangleTowerInclusion (i : ℤ) : triangleTowerOpen T i ⟶ triangleTowerWhole T i :=
  Functor.whiskerRight (Functor.whiskerLeft T Triangle.π₁Toπ₂) _

def triangleTowerQuotient (i : ℤ) : triangleTowerWhole T i ⟶ triangleTowerClosed T i :=
  Functor.whiskerRight (Functor.whiskerLeft T Triangle.π₂Toπ₃) _

def triangleTowerBoundary (i j : ℤ) (h : i+1=j) : triangleTowerClosed T i ⟶ triangleTowerOpen T j where
  app r := DerivedCategory.HomologySequence.δ (T.obj r) i j h
  naturality _ _ a := (DerivedCategory.homologyFunctor C 0).homologySequenceδ_naturality (T.map a) i j h

variable (dist : ∀ r, T.obj r ∈ distTriang _) (i j : ℤ) (h : i+1=j)

include dist in
theorem triangleTower_inclusion_exact (r) : ∃ z,
    (ShortComplex.mk ((triangleTowerBoundary T i j h).app r) ((triangleTowerInclusion T j).app r) z).Exact :=
  ⟨_,DerivedCategory.HomologySequence.exact₁ (T.obj r) (dist r) i j h⟩

include dist in
theorem triangleTower_whole_exact (r) : ∃ z,
    (ShortComplex.mk ((triangleTowerInclusion T i).app r) ((triangleTowerQuotient T i).app r) z).Exact :=
  ⟨_,DerivedCategory.HomologySequence.exact₂ (T.obj r) (dist r) i⟩

include dist in
theorem triangleTower_quotient_exact (r) : ∃ z,
    (ShortComplex.mk ((triangleTowerQuotient T i).app r) ((triangleTowerBoundary T i j h).app r) z).Exact :=
  ⟨_,DerivedCategory.HomologySequence.exact₃ (T.obj r) (dist r) i j h⟩

end DimensionGrowth.Deligne
