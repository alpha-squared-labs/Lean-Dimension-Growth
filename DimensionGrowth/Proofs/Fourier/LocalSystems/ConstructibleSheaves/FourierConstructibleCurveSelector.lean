/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleFunctor

/-! Constructible cuts with actual restriction isomorphisms on a finite
stratification. The same cut works before choosing a coefficient sheaf,
a finite precision, or an integral curve in the ambient variety. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X Y : Scheme.{0}} {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "Sh" => Sheaf X.smallEtaleTopology (ModuleCat.{0} R)

private theorem pullbackTest_isIso (f : Y ⟶ X) {F G : Sh} (u : F ⟶ G)
    (test : ∀ y : Y,IsIso ((Scheme.pointSmallEtale (geometricPoint y ≫ f)).sheafFiber.map u)) :
    IsIso ((arithmeticPullback f M).map u) := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' Y).jointlyReflectIsomorphisms M).isIso_iff _).mpr
  rintro ⟨_,⟨y⟩⟩
  exact (NatIso.isIso_map_iff (arithmeticPullbackStalk f M (geometricPoint y)) u).mpr (test y)

/-- The cut along an open restricts to its first argument as an actual
sheaf on every test scheme whose points all map into the open. -/
def constructibleOpenChoice_pullbackInside (O : X.Opens) (F G : Sh) (f : Y ⟶ X)
    (inside : ∀ y : Y,f y∈O) : (arithmeticPullback f M).obj (constructibleOpenChoice O F G) ≅
      (arithmeticPullback f M).obj F := by
  let L := openLocalization (R:=R) O.ι F
  let T := openLocalization (R:=R) O.ι G
  let v := (biprod.inl : L.X₁ ⟶ L.X₁ ⊞ T.X₃)
  have mem (y : Y) : (geometricPoint y ≫ f) default ∈ Set.range O.ι := by
    rw [Scheme.Opens.range_ι];simpa using inside y
  have a : IsIso ((arithmeticPullback f M).map v) := by
    apply pullbackTest_isIso
    intro y
    let P := (Scheme.pointSmallEtale (geometricPoint y ≫ f)).sheafFiber (A:=M)
    exact (((ShortComplex.Splitting.ofHasBinaryBiproduct L.X₁ T.X₃).shortExact.map_of_exact P).isIso_f_iff).mpr
      (openLocalization_zero_on_open O.ι (geometricPoint y ≫ f) G (mem y))
  have b := pullbackTest_isIso f L.f (fun y ↦ localization_interior_isIso O.ι F _ (mem y))
  exact (asIso ((arithmeticPullback f M).map v)).symm ≪≫ asIso ((arithmeticPullback f M).map L.f)

/-- The complementary piece retains the second argument on every test
scheme disjoint from the open, including positive-dimensional curves. -/
def constructibleOpenChoice_pullbackOutside (O : X.Opens) (F G : Sh) (f : Y ⟶ X)
    (outside : ∀ y : Y,f y∉O) : (arithmeticPullback f M).obj (constructibleOpenChoice O F G) ≅
      (arithmeticPullback f M).obj G := by
  let L := openLocalization (R:=R) O.ι F
  let T := openLocalization (R:=R) O.ι G
  let v := (biprod.snd : L.X₁ ⊞ T.X₃ ⟶ T.X₃)
  have out (y : Y) : (geometricPoint y ≫ f) default ∉ Set.range O.ι := by
    rw [Scheme.Opens.range_ι];simpa using outside y
  have a : IsIso ((arithmeticPullback f M).map v) := by
    apply pullbackTest_isIso
    intro y
    let P := (Scheme.pointSmallEtale (geometricPoint y ≫ f)).sheafFiber (A:=M)
    exact (((ShortComplex.Splitting.ofHasBinaryBiproduct L.X₁ T.X₃).shortExact.map_of_exact P).isIso_g_iff).mpr
      (extensionByZero_geometricBoundary O.ι _ _ (out y))
  have b := pullbackTest_isIso f T.g (fun y ↦ openLocalization_boundary_isIso O.ι _ G (out y))
  exact asIso ((arithmeticPullback f M).map v) ≪≫ (asIso ((arithmeticPullback f M).map T.g)).symm

/-- Finite open tests for a Boolean constructible cut. On each simultaneous
test stratum the chosen functor retains the correct input as a sheaf. -/
theorem constructibleSheafFunctor_finiteTests {S : Set X} (hS : IsConstructible S)
    (A B : Sh ⥤ Sh) [A.Additive] [B.Additive] :
    ∃ (L : Sh ⥤ Sh), L.Additive ∧ ∃ cuts : Finset X.Opens,
      ∀ {W : Scheme.{0}} (f : W ⟶ X), (∀ O∈cuts,(∀ w : W,f w∈O) ∨ (∀ w : W,f w∉O)) →
        ((∀ w : W,f w∈S) ∧ ∀ F : Sh,Nonempty ((arithmeticPullback f M).obj (L.obj F) ≅ (arithmeticPullback f M).obj (A.obj F))) ∨
        ((∀ w : W,f w∉S) ∧ ∀ F : Sh,Nonempty ((arithmeticPullback f M).obj (L.obj F) ≅ (arithmeticPullback f M).obj (B.obj F))) := by
  classical
  revert A B
  induction hS using IsConstructible.empty_union_induction with
  | open_retrocompact U op _ =>
    intro A B _ _
    let O : X.Opens := ⟨U,op⟩
    refine ⟨constructibleOpenFunctor O A B,inferInstance,{O},fun f dec ↦ ?_⟩
    rcases dec O (by simp) with h|h
    · exact .inl ⟨h,fun F ↦ ⟨constructibleOpenChoice_pullbackInside O (A.obj F) (B.obj F) f h⟩⟩
    · exact .inr ⟨h,fun F ↦ ⟨constructibleOpenChoice_pullbackOutside O (A.obj F) (B.obj F) f h⟩⟩
  | union U _ V _ ihU ihV =>
    intro A B _ _
    obtain ⟨E,ea,s,hd⟩ := ihV A B
    obtain ⟨D,da,t,he⟩ := ihU A E
    refine ⟨D,da,t∪s,fun f dec ↦ ?_⟩
    rcases he f (fun O mem ↦ dec O (Finset.mem_union_left s mem)) with ⟨h,on⟩|⟨h,off⟩
    · exact .inl ⟨fun w ↦ .inl (h w),on⟩
    · rcases hd f (fun O mem ↦ dec O (Finset.mem_union_right t mem)) with ⟨v,on⟩|⟨v,out⟩
      · exact .inl ⟨fun w ↦ .inr (v w),fun F ↦ ⟨(off F).some ≪≫ (on F).some⟩⟩
      · exact .inr ⟨fun w mem ↦ mem.elim (h w) (v w),fun F ↦ ⟨(off F).some ≪≫ (out F).some⟩⟩
  | compl U _ ih =>
    intro A B _ _
    obtain ⟨L,add,s,test⟩ := ih B A
    refine ⟨L,add,s,fun f dec ↦ ?_⟩
    rcases test f dec with ⟨h,yes⟩|⟨h,no⟩
    · exact .inr ⟨fun w x ↦ x (h w),yes⟩
    · exact .inl ⟨h,no⟩

/-- On each irreducible test scheme all finitely many open tests used by
the selector are simultaneously constant on one nonempty open. -/
theorem constructibleCuts_genericOpen [IrreducibleSpace Y] (s : Finset X.Opens) (f : Y ⟶ X) :
    ∃ O : Y.Opens,(O : Set Y).Nonempty ∧
      ∀ P∈s,(∀ y : Y,y∈O → f y∈P) ∨ (∀ y : Y,y∈O → f y∉P) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤,Set.univ_nonempty,by simp⟩
  | insert P s _ ih =>
    obtain ⟨O,ne,test⟩ := ih
    let V := f ⁻¹ᵁ P
    by_cases m : (V : Set Y).Nonempty
    · refine ⟨O⊓V,nonempty_preirreducible_inter O.isOpen V.isOpen ne m,?_⟩
      intro Q mem
      rcases Finset.mem_insert.mp mem with rfl|old
      · exact .inl fun _ y ↦ y.2
      · rcases test Q old with a|b
        · exact .inl fun y v ↦ a y v.1
        · exact .inr fun y v ↦ b y v.1
    · refine ⟨O,ne,?_⟩
      intro Q mem
      rcases Finset.mem_insert.mp mem with rfl|old
      · exact .inr fun y _ h ↦ m ⟨y,h⟩
      · exact test Q old

end DimensionGrowth.EtaleCompactSections
