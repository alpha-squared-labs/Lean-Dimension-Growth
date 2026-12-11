/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtalePunctureLocalization

/-! Localization at a finite set of closed geometric points of a curve.
The boundary quotient is recovered from its geometric stalks and has
no cohomology in positive degrees. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {I Ω : Type} [Finite I] [Field Ω] [IsSepClosed Ω]
  (p : I → (Spec (.of Ω) ⟶ X)) [∀ i, IsClosedImmersion (p i)]
variable {A : Type 1} [Category.{0} A] [HasLimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} A]
  [HasZeroMorphisms A] [AB5OfSize.{0,0} A]
local notation:max "P" i:max => Scheme.pointSmallEtale (p i)
local notation "D" i "," F => (P i).skyscraperSheaf ((P i).sheafFiber.obj F)
local notation:max "val" i:max => p i (default : Spec (.of Ω))

/-- Send a section to its germs at the punctures. -/
def punctureGerms (F : Sheaf X.smallEtaleTopology A) :
    F ⟶ ∏ᶜ fun i ↦ D i,F :=
  Pi.lift fun i ↦ (P i).skyscraperSheafAdjunction.unit.app F

omit [HasColimitsOfSize.{0,0} A] [HasZeroMorphisms A] [AB5OfSize.{0,0} A] in
private theorem product_iso_at {B : A} {T : I → A} (i : I) (f : ∀ j, B ⟶ T j)
    (hi : IsIso (f i)) (hz : ∀ j, j ≠ i → IsZero (T j)) : IsIso (Pi.lift f) := by
  refine ⟨⟨Pi.π T i ≫ inv (f i),by simp,?_⟩⟩
  apply Pi.hom_ext
  intro j
  by_cases h : j = i
  · subst j
    simp
  · exact (hz j h).eq_of_tgt _ _

private theorem punctureGerms_at (F : Sheaf X.smallEtaleTopology A)
    (distinct : Function.Injective fun i ↦ val i) (i : I) :
    IsIso ((P i).sheafFiber.map (punctureGerms p F)) := by
  classical
  let B := fun j ↦ D j,F
  let G := (P i).sheafFiber (A := A)
  let t := fun j ↦ (P j).skyscraperSheafAdjunction.unit.app F
  have hi : IsIso (G.map (t i)) := by
    have := closedPoint_skyscraper_counit_isIso (p i) (G.obj F)
    rw [IsIso.eq_inv_of_inv_hom_id ((P i).skyscraperSheafAdjunction.left_triangle_components F)]
    infer_instance
  have hz (j : I) (h : j ≠ i) : IsZero (G.obj (B j)) := by
    apply closedPoint_skyscraper_off
    rintro ⟨v,hv⟩
    obtain rfl := Subsingleton.elim v default
    exact h (distinct hv)
  have big := product_iso_at i (fun j ↦ G.map (t j)) hi hz
  let := Fintype.ofFinite I
  have eq := map_lift_piComparison G B F t
  change IsIso (G.map (Pi.lift t))
  have : IsIso (G.map (Pi.lift t) ≫ piComparison G B) := eq ▸ big
  exact IsIso.of_isIso_comp_right _ (piComparison G B)

private theorem punctureGerms_off {K : Type} [Field K] [IsSepClosed K]
    (F : Sheaf X.smallEtaleTopology A) (s : Spec (.of K) ⟶ X)
    (outside : ∀ i, s default ∉ Set.range (p i))
    (z : IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj F)) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber.map (punctureGerms p F)) := by
  let B := fun i ↦ D i,F
  let G := (Scheme.pointSmallEtale s).sheafFiber (A := A)
  let := Fintype.ofFinite I
  have vanish : IsZero (∏ᶜ fun i ↦ G.obj (B i)) := by
    rw [IsZero.iff_id_eq_zero]
    exact Pi.hom_ext _ _ fun i ↦ (closedPoint_skyscraper_off (p i) _ s (outside i)).eq_of_tgt _ _
  exact z.isIso (vanish.of_iso (asIso (piComparison G B))) _

private structure LocalizationPoint (S : Scheme.{0}) where
  K : Type
  [field : Field K]
  [sep : IsSepClosed K]
  point : Spec (.of K) ⟶ S

attribute [local instance] LocalizationPoint.field LocalizationPoint.sep

variable {FC : A → A → Type} {CA : A → Type} [∀ B E, FunLike (FC B E) (CA B) (CA E)]
  [ConcreteCategory.{0} A FC] [(forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{0,0} (forget A)]
  [hJ : X.smallEtaleTopology.HasSheafCompose (forget A)]

include hJ in

/-- A sheaf supported on a finite family of distinct closed geometric
points is the product of its stalk skyscrapers via the actual germ map. -/
theorem punctureGerms_isIso (F : Sheaf X.smallEtaleTopology A)
    (distinct : Function.Injective fun i ↦ val i)
    (supported : ∀ x : X, (∀ i, x ≠ val i) →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj F)) :
    IsIso (punctureGerms p F) := by
  let Good := {z : LocalizationPoint X //
    IsIso ((Scheme.pointSmallEtale z.point).sheafFiber.map (punctureGerms p F))}
  let q (a : Good) := a.1.point
  have cover : ⋃ a, Set.range (q a) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases h : ∃ i, val i = x
    · obtain ⟨i,rfl⟩ := h
      let z : LocalizationPoint X := { K := Ω, point := p i }
      let a : Good := ⟨z,punctureGerms_at p F distinct i⟩
      exact Set.mem_iUnion.mpr ⟨a,(default : Spec (.of Ω)),rfl⟩
    · have outside (i : I) : x ≠ val i := fun h' ↦ h ⟨i,h'.symm⟩
      let z : LocalizationPoint X := { K := SeparableClosure (X.residueField x), point := geometricPoint x }
      have iso := punctureGerms_off p F (geometricPoint x) (fun i ↦ by
        rintro ⟨v,hv⟩
        obtain rfl := Subsingleton.elim v default
        exact outside i ((geometricPoint_image x).symm.trans hv.symm)) (supported x outside)
      let a : Good := ⟨z,iso⟩
      exact Set.mem_iUnion.mpr ⟨a,default,geometricPoint_image x⟩
  apply (((Scheme.isConservative_pointSmallEtale q cover).jointlyReflectIsomorphisms A).isIso_iff _).mpr
  rintro ⟨_,⟨a⟩⟩
  exact a.2

variable {U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]

/-- A finite list of distinct rational geometric punctures suffices for the
comparison with ordinary cohomology in every degree at least two. -/
theorem compactConstantInclusion_cohomology_bijective {R : Type} [Ring R] (M : ModuleCat.{0} R)
    (distinct : Function.Injective fun i ↦ val i)
    (boundary : ∀ x : X, x ∉ Set.range j → ∃ i, val i = x) (n : ℕ) :
    Function.Bijective (Sheaf.H.map (compactConstantInclusion j M) (n+2)) := by
  classical
  let L := compactConstantLocalization j M
  have supported (x : X) (h : ∀ i, x ≠ val i) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj L.X₃) := by
    apply compactConstantLocalization_zero_on_open
    rw [geometricPoint_image]
    by_contra hn
    obtain ⟨i,hi⟩ := boundary x hn
    exact h i hi.symm
  have := punctureGerms_isIso p L.X₃ distinct supported
  exact cohomology_bijective_of_punctureQuotient (fun i ↦ P i)
    (fun i ↦ (P i).sheafFiber.obj L.X₃) (compactConstantLocalization_shortExact j M)
    (asIso (punctureGerms p L.X₃)) n

/-- The normalized mod-two trace on a punctured component, expressed via
the actual compact inclusion and the complete-curve Kummer degree. -/
def compactComponentDegreeOfPunctures
    (distinct : Function.Injective fun i ↦ val i)
    (boundary : ∀ x : X, x ∉ Set.range j → ∃ i, val i = x)
    (two : IsUnit (2 : Γ(X,⊤))) (degree : Sheaf.H.{0} (etaleUnits X) 1 →+ ℤ)
    {a : Sheaf.H.{0} (etaleUnits X) 1} (one : degree a = 1)
    (divide : ∀ z, degree z = 0 → ∃ w, 2 • w = z)
    (brauer : ∀ b : Sheaf.H.{0} (etaleUnits X) 2, 2 • b = 0 → b = 0) :
    compactCohomology j (constantModTwoModule U) 2 ≃+ ZMod 2 :=
  (AddEquiv.ofBijective (Sheaf.H.map (compactModTwoInclusion j) 2)
    (compactConstantInclusion_cohomology_bijective p j _ distinct boundary 0)).trans
      (modTwoTopDegree X two degree one divide brauer)

end DimensionGrowth.EtaleCompactSections
