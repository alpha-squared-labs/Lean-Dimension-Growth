/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleInterior

/-! A single additive functor cuts the entire coefficient diagram along a
constructible set. Thus transition maps are induced by the original sheaf
maps at every precision. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology ZeroObject
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "Sh" => Sheaf X.smallEtaleTopology (ModuleCat.{0} R)
local notation "part" O:arg => etaleModuleOpenRestriction (Scheme.Opens.ι O) R ⋙ extensionByZero (Scheme.Opens.ι O) R

/-- The boundary quotient of the localization counit as an additive functor. -/
abbrev constructibleBoundaryFunctor (O : X.Opens) : Sh ⥤ Sh where
  obj F := cokernel ((extensionByZeroAdjunction (R := R) O.ι).counit.app F)
  map {F G} u := cokernel.map _ _ ((part O).map u) u ((extensionByZeroAdjunction (R := R) O.ι).counit.naturality u)
  map_id F := by
    apply (cancel_epi (cokernel.π ((extensionByZeroAdjunction (R := R) O.ι).counit.app F))).mp
    simp
  map_comp {F G H} u w := by
    apply (cancel_epi (cokernel.π ((extensionByZeroAdjunction (R := R) O.ι).counit.app F))).mp
    simp

instance (O : X.Opens) : (constructibleBoundaryFunctor (R := R) O).Additive where
  map_add {F G} u w := by
    apply (cancel_epi (cokernel.π ((extensionByZeroAdjunction (R := R) O.ι).counit.app F))).mp
    simp [constructibleBoundaryFunctor,Preadditive.comp_add,Preadditive.add_comp]

def constructiblePairFunctor (A B : Sh ⥤ Sh) : Sh ⥤ Sh where
  obj F := A.obj F ⊞ B.obj F
  map u := biprod.map (A.map u) (B.map u)
  map_id F := by apply biprod.hom_ext <;> simp
  map_comp u w := by apply biprod.hom_ext <;> simp

instance (A B : Sh ⥤ Sh) [A.Additive] [B.Additive] : (constructiblePairFunctor A B).Additive where
  map_add {F G} u w := by
    apply biprod.hom_ext <;> simp [constructiblePairFunctor,Preadditive.add_comp,Preadditive.comp_add]

/-- Apply two functors on opposite sides of an open cut, on both objects
and morphisms of sheaves. -/
def constructibleOpenFunctor (O : X.Opens) (A B : Sh ⥤ Sh) : Sh ⥤ Sh :=
  constructiblePairFunctor (A ⋙ (part O)) (B ⋙ constructibleBoundaryFunctor O)

instance (O : X.Opens) (A B : Sh ⥤ Sh) [A.Additive] [B.Additive] : (constructibleOpenFunctor O A B).Additive := by
  have : (etaleModuleOpenRestriction O.ι R).Additive :=
    (etaleModuleOpenRestriction O.ι R).additive_of_preserves_binary_products
  have : (extensionByZero O.ι R).IsLeftAdjoint := (extensionByZeroAdjunction O.ι).isLeftAdjoint
  have : PreservesBinaryBiproducts (extensionByZero O.ι R) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (extensionByZero O.ι R).Additive := Functor.additive_of_preservesBinaryBiproducts _
  exact inferInstanceAs (constructiblePairFunctor (A ⋙ (part O)) (B ⋙ constructibleBoundaryFunctor O)).Additive

/-- One additive selector for the whole category, including all reduction
maps of any diagram, with geometric stalk isomorphisms on each side. -/
theorem constructibleSheafFunctor_exists {S : Set X} (construct : IsConstructible S)
    (A B : Sh ⥤ Sh) [A.Additive] [B.Additive] :
    ∃ (D : Sh ⥤ Sh), D.Additive ∧ ∀ (F : Sh) (Ω : Type) [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X),
      (p default ∈ S → Nonempty ((Scheme.pointSmallEtale p).sheafFiber.obj (D.obj F) ≅
        (Scheme.pointSmallEtale p).sheafFiber.obj (A.obj F))) ∧
      (p default ∉ S → Nonempty ((Scheme.pointSmallEtale p).sheafFiber.obj (D.obj F) ≅
        (Scheme.pointSmallEtale p).sheafFiber.obj (B.obj F))) := by
  revert A B
  induction construct using IsConstructible.empty_union_induction with
  | open_retrocompact U op _ =>
    intro A B _ _
    let O : X.Opens := ⟨U,op⟩
    exact ⟨constructibleOpenFunctor O A B,inferInstance,fun F _ _ _ p ↦
      ⟨fun h ↦ ⟨constructibleOpenChoice_inside O (A.obj F) (B.obj F) p h⟩,
       fun h ↦ ⟨constructibleOpenChoice_outside O (A.obj F) (B.obj F) p h⟩⟩⟩
  | union U _ V _ ihU ihV =>
    intro A B _ _
    obtain ⟨E,ea,he⟩ := ihV A B
    obtain ⟨D,da,hd⟩ := ihU A E
    refine ⟨D,da,fun F Ω _ _ p ↦ ⟨?_,?_⟩⟩
    · intro mem
      by_cases h : p default ∈ U
      · exact (hd F Ω p).1 h
      · exact ⟨((hd F Ω p).2 h).some ≪≫ ((he F Ω p).1 (mem.resolve_left h)).some⟩
    · intro out
      exact ⟨((hd F Ω p).2 (fun h ↦ out (.inl h))).some ≪≫ ((he F Ω p).2 (fun h ↦ out (.inr h))).some⟩
  | compl U _ ih =>
    intro A B _ _
    obtain ⟨D,da,hd⟩ := ih B A
    exact ⟨D,da,fun F Ω _ _ p ↦ ⟨(hd F Ω p).2,fun h ↦ (hd F Ω p).1 (by simpa using h)⟩⟩

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {V : Scheme.{0}}
local notation "M" => ModuleCat.{0} R
local notation "Sh" => Sheaf V.smallEtaleTopology (ModuleCat.{0} R)

/-- A single additive functor realizes the constructible domain and preserves
the input sheaf on the entire marked open. It acts on a tower by composition,
with each transition obtained by applying this same functor. -/
theorem fourierConstructibleFunctor_interior {D : Set V} (hD : IsConstructible D)
    (O : V.Opens) (inside : (O : Set V) ⊆ D) :
    ∃ (L : Sh ⥤ Sh), L.Additive ∧ ∀ F : Sh, FourierConstructibleStalks D F (L.obj F) ∧
      Nonempty ((arithmeticPullback O.ι M).obj (L.obj F) ≅ (arithmeticPullback O.ι M).obj F) := by
  obtain ⟨B,ba,st⟩ := constructibleSheafFunctor_exists hD (𝟭 Sh) (0 : Sh ⥤ Sh)
  let L := constructibleOpenFunctor O (𝟭 Sh) B
  refine ⟨L,inferInstance,fun F ↦ ⟨?_,⟨constructibleOpenChoice_restriction O F (B.obj F)⟩⟩⟩
  intro Ω _ _ p
  constructor
  · intro mem
    by_cases h : p default ∈ O
    · exact ⟨constructibleOpenChoice_inside O F (B.obj F) p h⟩
    · exact ⟨constructibleOpenChoice_outside O F (B.obj F) p h ≪≫ ((st F Ω p).1 mem).some⟩
  · intro out
    let Z := (0 : Sh ⥤ Sh)
    have zero : IsZero (Z.obj F) := ((evaluation Sh Sh).obj F).map_isZero (isZero_zero (Sh ⥤ Sh))
    have empty := ((Scheme.pointSmallEtale p).sheafFiber (A := M)).map_isZero zero
    exact empty.of_iso (constructibleOpenChoice_outside O F (B.obj F) p (fun h ↦ out (inside h)) ≪≫
      ((st F Ω p).2 out).some)

end DimensionGrowth
