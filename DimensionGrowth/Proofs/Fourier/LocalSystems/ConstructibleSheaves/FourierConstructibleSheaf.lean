/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCohomology
public import Mathlib.Topology.Constructible

/-! Realizing a constructible domain on the full étale site. Cutting along
an open uses the localization sequence on the two sides. Finite Boolean
combinations are constructed by iterating this operation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R

/-- The two input sheaves on the open and its closed complement. -/
abbrev constructibleOpenChoice (O : X.Opens) (F G : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :=
  (openLocalization (R := R) O.ι F).X₁ ⊞ (openLocalization (R := R) O.ι G).X₃

/-- The identification on the open is an isomorphism of sheaves. -/
def constructibleOpenChoice_restriction (O : X.Opens) (F G : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    (arithmeticPullback O.ι M).obj (constructibleOpenChoice O F G) ≅ (arithmeticPullback O.ι M).obj F := by
  let L := openLocalization (R := R) O.ι F
  let T := openLocalization (R := R) O.ι G
  let res := etaleModuleOpenRestriction O.ι R
  have : PreservesFiniteColimits res := preservesFiniteColimits_of_natIso (arithmeticPullbackOpenRestriction M O.ι)
  have z : IsZero (res.obj T.X₃) := ((openLocalization_shortExact O.ι G).map_of_exact res).isIso_f_iff.mp
    (localization_restriction_isIso O.ι G)
  have inc : IsIso (res.map (biprod.inl : L.X₁ ⟶ L.X₁ ⊞ T.X₃)) :=
    (((ShortComplex.Splitting.ofHasBinaryBiproduct L.X₁ T.X₃).shortExact.map_of_exact res).isIso_f_iff).mpr z
  have f : IsIso (res.map L.f) := localization_restriction_isIso O.ι F
  let cmp := arithmeticPullbackOpenRestriction M O.ι
  exact cmp.app _ ≪≫ (asIso (res.map (biprod.inl : L.X₁ ⟶ L.X₁ ⊞ T.X₃))).symm ≪≫
    asIso (res.map L.f) ≪≫ (cmp.app F).symm

local notation "st" R:arg p:arg => (Scheme.pointSmallEtale p).sheafFiber (A := ModuleCat.{0} R)

/-- The actual geometric stalk on the open. -/
def constructibleOpenChoice_inside (O : X.Opens) (F G : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X) (h : p default ∈ O) :
    (st R p).obj (constructibleOpenChoice O F G) ≅ (st R p).obj F := by
  have pt : p default ∈ Set.range O.ι := by rwa [Scheme.Opens.range_ι]
  let L := openLocalization (R := R) O.ι F
  let T := openLocalization (R := R) O.ι G
  have z := openLocalization_zero_on_open (R := R) O.ι p G pt
  have : IsIso ((st R p).map (biprod.inl : L.X₁ ⟶ L.X₁ ⊞ T.X₃)) :=
    (((ShortComplex.Splitting.ofHasBinaryBiproduct L.X₁ T.X₃).shortExact.map_of_exact (st R p)).isIso_f_iff).mpr z
  have : IsIso ((st R p).map L.f) := localization_interior_isIso O.ι F p pt
  exact (asIso ((st R p).map (biprod.inl : L.X₁ ⟶ L.X₁ ⊞ T.X₃))).symm ≪≫ asIso ((st R p).map L.f)

/-- The actual geometric stalk on the complementary closed set. -/
def constructibleOpenChoice_outside (O : X.Opens) (F G : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X) (h : p default ∉ O) :
    (st R p).obj (constructibleOpenChoice O F G) ≅ (st R p).obj G := by
  have pt : p default ∉ Set.range O.ι := by rwa [Scheme.Opens.range_ι]
  let L := openLocalization (R := R) O.ι F
  let T := openLocalization (R := R) O.ι G
  have z : IsZero ((st R p).obj L.X₁) := extensionByZero_geometricBoundary O.ι _ p pt
  have : IsIso ((st R p).map (biprod.snd : L.X₁ ⊞ T.X₃ ⟶ T.X₃)) :=
    (((ShortComplex.Splitting.ofHasBinaryBiproduct L.X₁ T.X₃).shortExact.map_of_exact (st R p)).isIso_g_iff).mpr z
  have : IsIso ((st R p).map T.g) := openLocalization_boundary_isIso O.ι p G pt
  exact asIso ((st R p).map (biprod.snd : L.X₁ ⊞ T.X₃ ⟶ T.X₃)) ≪≫ (asIso ((st R p).map T.g)).symm

/-- Finite Boolean combinations of open retrocompact sets admit an actual
module sheaf with the prescribed stalks on both sides, over arbitrary fields
of geometric points. -/
theorem constructibleChoice_exists {S : Set X} (hS : IsConstructible S) (F G : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    ∃ H : Sheaf X.smallEtaleTopology (ModuleCat.{0} R), ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X),
      (p default ∈ S → Nonempty ((st R p).obj H ≅ (st R p).obj F)) ∧
      (p default ∉ S → Nonempty ((st R p).obj H ≅ (st R p).obj G)) := by
  revert F G
  induction hS using IsConstructible.empty_union_induction with
  | open_retrocompact U op _ =>
    intro F G
    let O : X.Opens := ⟨U,op⟩
    exact ⟨constructibleOpenChoice O F G,fun _ _ _ p ↦
      ⟨fun h ↦ ⟨constructibleOpenChoice_inside O F G p h⟩,
       fun h ↦ ⟨constructibleOpenChoice_outside O F G p h⟩⟩⟩
  | union A _ B _ ihA ihB =>
    intro F G
    obtain ⟨L,lh⟩ := ihB F G
    obtain ⟨H,hh⟩ := ihA F L
    refine ⟨H,fun Ω _ _ p ↦ ⟨?_,?_⟩⟩
    · intro inside
      by_cases a : p default ∈ A
      · exact (hh Ω p).1 a
      · exact ⟨((hh Ω p).2 a).some ≪≫ ((lh Ω p).1 (inside.resolve_left a)).some⟩
    · intro out
      exact ⟨((hh Ω p).2 (fun a ↦ out (.inl a))).some ≪≫ ((lh Ω p).2 (fun b ↦ out (.inr b))).some⟩
  | compl A _ ih =>
    intro F G
    obtain ⟨H,hh⟩ := ih G F
    exact ⟨H,fun Ω _ _ p ↦ ⟨(hh Ω p).2,fun h ↦ (hh Ω p).1 (by simpa using h)⟩⟩

end DimensionGrowth.EtaleCompactSections
