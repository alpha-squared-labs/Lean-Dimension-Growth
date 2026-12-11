/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldHilbert90
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic

/-! The iterated fibre product of a finite Galois field chart splits into
one copy of the chart for each normalized tuple of deck transformations. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
local notation "S" => Spec (CommRingCat.of K)
local notation "J" => (S).smallEtaleTopology
local notation "T" => galoisObject K L
local notation "G" => L ≃ₐ[K] L

theorem deck_one : deck K L 1 = 𝟙 T := by
  apply (Scheme.Etale.forget S ⋙ Over.forget S).map_injective
  exact Spec.map_id _

/-- A homogeneous tuple gives a point of the Čech nerve over the splitting field. -/
def galoisCechSheet {n : ℕ} (g : Fin (n+1) → G) : T ⟶ ∏ᶜ fun _ : Fin (n+1) ↦ T :=
  Pi.lift fun i ↦ deck K L (g i)

@[reassoc]
theorem deck_galoisCechSheet {n : ℕ} (h : G) (g : Fin (n+1) → G) :
    deck K L h ≫ galoisCechSheet K L g = galoisCechSheet K L (fun i ↦ h * g i) := by
  apply Pi.hom_ext
  intro j
  simp only [galoisCechSheet,Category.assoc,Pi.lift_comp_π,deck_mul]

theorem galoisNormalizedSheets_cover (n : ℕ) :
    Sieve.ofArrows (fun _ : Fin n → G ↦ T)
      (fun g ↦ galoisCechSheet K L (Fin.cons 1 g)) ∈ (J) _ := by
  have pts := Scheme.isConservative_pointSmallEtale (fun s : S ↦ geometricPoint s) (by
    ext s
    simp only [Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
    exact ⟨s,default,geometricPoint_image s⟩)
  apply (pts.jointly_reflect_ofArrows_mem _).mpr
  rintro ⟨_,⟨s⟩⟩ w
  let Φ := Scheme.pointSmallEtale (geometricPoint s)
  let V := fun _ : Fin (n+1) ↦ T
  let x := Φ.fiber.map (Pi.π V 0) w
  choose g hg using fun i : Fin n ↦ (deck_enumerates K L s x).surjective (Φ.fiber.map (Pi.π V i.succ) w)
  refine ⟨g,x,?_⟩
  let e := (asIso (piComparison Φ.fiber V) ≪≫ Types.productIso _).toEquiv
  have ev (z : Φ.fiber.obj (∏ᶜ V)) (i : Fin (n+1)) : e z i = Φ.fiber.map (Pi.π V i) z :=
    ConcreteCategory.congr_hom ((Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (Types.productIso_hom_comp_eval _ i)).trans (piComparison_comp_π ..)) z
  apply e.injective
  funext i
  rw [ev,ev,← Functor.map_comp_apply, galoisCechSheet, Pi.lift_comp_π]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Fin.cons_zero,deck_one]; rfl
  · exact hg j

theorem galoisNormalizedSheets_overlap {n : ℕ} {g h : Fin n → G} {W : (S).Etale}
    (a b : W ⟶ T)
    (eq : a ≫ galoisCechSheet K L (Fin.cons 1 g) = b ≫ galoisCechSheet K L (Fin.cons 1 h)) :
    a = b ∧ (g = h ∨ IsEmpty W.left) := by
  have coord (i : Fin (n+1)) := congrArg (· ≫ Pi.π (fun _ : Fin (n+1) ↦ T) i) eq
  simp only [Category.assoc,galoisCechSheet,Pi.lift_comp_π] at coord
  have same : a = b := by simpa [deck_one] using coord 0
  subst b
  refine ⟨rfl,or_iff_not_imp_left.mpr (fun ne ↦ ⟨fun w ↦ ne ?_⟩)⟩
  let s : S := W.hom w
  let Φ := Scheme.pointSmallEtale (geometricPoint s)
  obtain ⟨t,_⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective
    (geometricPoint s) (geometricPoint_image s) W ⟨w,rfl⟩
  funext i
  apply (deck_enumerates K L s (Φ.fiber.map a t)).injective
  exact (Φ.fiber.map_comp_apply a _ t).symm.trans
    ((congrArg (fun f ↦ Φ.fiber.map f t) (coord i.succ)).trans (Φ.fiber.map_comp_apply a _ t))

/-- Values on normalized sheets can be prescribed independently for any abelian sheaf. -/
theorem galoisCechSheet_amalgamate (F : Sheaf (J) AddCommGrpCat.{0}) (n : ℕ)
    (u : (Fin n → G) → F.obj.obj (op T)) :
    ∃! v : F.obj.obj (op (∏ᶜ fun _ : Fin (n+1) ↦ T)),
      ∀ g, F.obj.map (galoisCechSheet K L (Fin.cons 1 g)).op v = u g := by
  let P := F.obj ⋙ forget AddCommGrpCat.{0}
  let sh := (isSheaf_iff_isSheaf_of_type J P).mp ((sheafCompose J (forget AddCommGrpCat.{0})).obj F).property
  apply (Presieve.isSheafFor_arrows_iff P _).mp (sh.isSheafFor _ (galoisNormalizedSheets_cover K L n)) u
  intro g h W a b eq
  obtain ⟨rfl,rfl|empty⟩ := galoisNormalizedSheets_overlap K L a b eq
  · rfl
  · apply F.isSeparated W ⊥ _ _ _ (fun _ _ h ↦ h.elim)
    exact not_not.mp fun h ↦ empty.false ((bot_not_cover_iff W).mp h).some

end DimensionGrowth.EtaleField
