/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleCurveSelector

/-! One additive selector simultaneously retains the required geometric
stalks, the entire marked open and the restrictions to arbitrary test strata. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology ZeroObject
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X : Scheme.{0}} {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "Sh" => Sheaf X.smallEtaleTopology M

@[expose] def FourierFiniteCut (L : Sh ⥤ Sh) : Prop :=
  ∃ cuts : Finset X.Opens,∀ {W : Scheme.{0}} (f : W ⟶ X),
    (∀ P ∈ cuts, (∀ w : W,f w∈P) ∨ (∀ w : W,f w∉P)) →
    (∀ F : Sh,Nonempty ((arithmeticPullback f M).obj (L.obj F) ≅ (arithmeticPullback f M).obj F)) ∨
    (∀ F : Sh,IsZero ((arithmeticPullback f M).obj (L.obj F)))

/-- The cut can be chosen with a genuine generic restriction on every
irreducible test curve, while retaining the stalks and the specified open. -/
theorem fourierConstructibleFunctor_stratified {S : Set X} (hS : IsConstructible S) (O : X.Opens)
    (inside : (O : Set X) ⊆ S) : ∃ L : Sh ⥤ Sh, L.Additive ∧ FourierFiniteCut L ∧
      ∀ F : Sh, FourierConstructibleStalks S F (L.obj F) ∧
        Nonempty ((arithmeticPullback O.ι M).obj (L.obj F) ≅ (arithmeticPullback O.ι M).obj F) := by
  classical
  let Z := (0 : Sh ⥤ Sh)
  have zero (F : Sh) : IsZero (Z.obj F) := ((evaluation Sh Sh).obj F).map_isZero (isZero_zero (Sh ⥤ Sh))
  obtain ⟨B,ba,s,test⟩ := constructibleSheafFunctor_finiteTests hS (𝟭 Sh) Z
  let L := constructibleOpenFunctor O (𝟭 Sh) B
  have spec {W : Scheme.{0}} (f : W ⟶ X)
      (dec : ∀ P ∈ insert O s,(∀ w : W,f w∈P) ∨ (∀ w : W,f w∉P)) :
      ((∀ w : W,f w∈S) ∧ ∀ F : Sh,Nonempty ((arithmeticPullback f M).obj (L.obj F) ≅ (arithmeticPullback f M).obj F)) ∨
      ((∀ w : W,f w∉S) ∧ ∀ F : Sh,IsZero ((arithmeticPullback f M).obj (L.obj F))) := by
    rcases dec O (Finset.mem_insert_self ..) with on|out
    · exact .inl ⟨fun w ↦ inside (on w),fun F ↦ ⟨constructibleOpenChoice_pullbackInside O F (B.obj F) f on⟩⟩
    · have e (F : Sh) := constructibleOpenChoice_pullbackOutside O F (B.obj F) f out
      rcases test f (fun P mem ↦ dec P (Finset.mem_insert_of_mem mem)) with ⟨yes,h⟩|⟨no,h⟩
      · exact .inl ⟨yes,fun F ↦ ⟨e F ≪≫ (h F).some⟩⟩
      · exact .inr ⟨no,fun F ↦ ((arithmeticPullback f M).map_isZero (zero F)).of_iso (e F ≪≫ (h F).some)⟩
  refine ⟨L,inferInstance,⟨insert O s,fun f dec ↦ (spec f dec).imp And.right And.right⟩,fun F ↦ ⟨?_,
    ⟨constructibleOpenChoice_restriction O F (B.obj F)⟩⟩⟩
  intro Ω _ _ p
  have dec (P : X.Opens) : (∀ w : Spec (.of Ω),p w∈P) ∨ (∀ w : Spec (.of Ω),p w∉P) := by
    by_cases h : p default∈P
    · exact .inl fun w ↦ (Subsingleton.elim w default) ▸ h
    · exact .inr fun w ↦ (Subsingleton.elim w default) ▸ h
  let st := (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber (A:=M)
  let c (G : Sh) : st.obj ((arithmeticPullback p M).obj G) ≅ (Scheme.pointSmallEtale p).sheafFiber.obj G :=
    (arithmeticPullbackStalk p M (𝟙 _)).app G ≪≫ eqToIso (by simp)
  rcases spec p (fun P _ ↦ dec P) with ⟨yes,e⟩|⟨no,zero'⟩
  · exact ⟨fun _ ↦ ⟨(c _).symm ≪≫ st.mapIso (e F).some ≪≫ c F⟩,fun h ↦ (h (yes default)).elim⟩
  · exact ⟨fun h ↦ (no default h).elim,fun _ ↦ (st.map_isZero (zero' F)).of_iso (c _).symm⟩

end DimensionGrowth
