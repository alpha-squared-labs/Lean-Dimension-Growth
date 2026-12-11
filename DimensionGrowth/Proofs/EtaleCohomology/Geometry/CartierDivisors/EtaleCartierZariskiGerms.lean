/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierOpenOrder
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Functions on the Zariski local ring of a pointed étale neighbourhood
have germs in the geometric local ring. Faithful flatness of étale local
maps detects equality before passage to the geometric stalk. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
local notation "Φ" => Scheme.pointSmallEtale s
local notation "O" => etaleRingSections X

abbrev pointedOpen (U : X.Etale) (W : U.left.Opens) := Scheme.Etale.mk (W.ι ≫ U.hom)
abbrev pointedOpenTo (U : X.Etale) (W : U.left.Opens) : pointedOpen U W ⟶ U :=
  MorphismProperty.Over.homMk W.ι rfl

variable (U : X.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj U)
local notation "q" => x.left (default : Spec (.of Ω))

def pointedOpenLift (W : U.left.Opens) (h : q ∈ W) : (Φ).fiber.obj (pointedOpen U W) := by
  let hi : q ∈ Set.range W.ι := (Scheme.Opens.range_ι _).symm ▸ h
  exact Over.homMk (liftPointToOpen W.ι x.left hi)
    ((Category.assoc ..).symm.trans ((congrArg (· ≫ U.hom) (liftPointToOpen_fac W.ι x.left hi)).trans (Over.w x)))

private theorem pointedOpenLift_to (W : U.left.Opens) (h : q ∈ W) :
    (Φ).fiber.map (pointedOpenTo U W) (pointedOpenLift s U x W h) = x :=
  Over.OverMorphism.ext (liftPointToOpen_fac W.ι x.left ((Scheme.Opens.range_ι _).symm ▸ h))

/-- A Zariski section near the chosen lift has a geometric étale germ. -/
def pointedOpenSectionGerm (W : U.left.Opens) (h : q ∈ W) : Γ(U.left,W) ⟶ etaleCartierRingGerm s :=
  W.ι.appLE W ⊤ (fun w _ ↦ w.property) ≫
    (Φ).toPresheafFiber (pointedOpen U W) (pointedOpenLift s U x W h) (O)

theorem pointedOpenSectionGerm_restrict (W : U.left.Opens) (h : q ∈ W) (i : W ⟶ ⊤) :
    U.left.presheaf.map i.op ≫ pointedOpenSectionGerm s U x W h = (Φ).toPresheafFiber U x (O) := by
  dsimp only [pointedOpenSectionGerm]
  rw [← Category.assoc,W.ι.map_appLE]
  have eq : W.ι.appLE ⊤ ⊤ (show ⊤ ≤ W.ι ⁻¹ᵁ ⊤ from le_top) = W.ι.appTop := W.ι.app_eq_appLE.symm
  rw [eq]
  change (O).map (pointedOpenTo U W).op ≫ (Φ).toPresheafFiber _ _ (O) = _
  rw [(Φ).toPresheafFiber_w,pointedOpenLift_to]

theorem etaleRingGerm_eq_of_zariski (a b : Γ(U.left,⊤))
    (h : U.left.presheaf.germ ⊤ q trivial a = U.left.presheaf.germ ⊤ q trivial b) :
    (Φ).toPresheafFiber U x (O) a = (Φ).toPresheafFiber U x (O) b := by
  obtain ⟨W,hw,i,j,eq⟩ := U.left.presheaf.germ_eq q trivial trivial a b h
  have h' := congrArg (pointedOpenSectionGerm s U x W hw) eq
  rw [← CommRingCat.comp_apply,← CommRingCat.comp_apply,
    pointedOpenSectionGerm_restrict,pointedOpenSectionGerm_restrict] at h'
  exact h'

theorem etaleRingGerm_isUnit_of_zariski (a : Γ(U.left,⊤))
    (h : IsUnit (U.left.presheaf.germ ⊤ q trivial a)) :
    IsUnit ((Φ).toPresheafFiber U x (O) a) := by
  obtain ⟨W,i,hw,unit⟩ := U.left.toRingedSpace.isUnit_res_of_isUnit_germ ⊤ a q trivial h
  have eq := ConcreteCategory.congr_hom (pointedOpenSectionGerm_restrict s U x W hw i) a
  exact eq ▸ unit.map (pointedOpenSectionGerm s U x W hw).hom

private theorem etaleLocalMap_injective {T Y : Scheme.{0}} (f : T ⟶ Y) [Etale f] (t : T) :
    Function.Injective (f.stalkMap t) := by
  let R := Y.presheaf.stalk (f t)
  let S := T.presheaf.stalk t
  let := (f.stalkMap t).hom.toAlgebra
  have : Module.Flat R S := Flat.stalkMap f t
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (f.stalkMap t).hom)
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective R S

/-- Equality of geometric germs of two functions on the same étale test
object is already equality in its ordinary local ring. -/
theorem etaleRingGerm_eq_iff_zariski (a b : Γ(U.left,⊤)) :
    (Φ).toPresheafFiber U x (O) a = (Φ).toPresheafFiber U x (O) b ↔
      U.left.presheaf.germ ⊤ q trivial a = U.left.presheaf.germ ⊤ q trivial b := by
  refine ⟨?_,etaleRingGerm_eq_of_zariski s U x a b⟩
  intro h
  obtain ⟨V,f,y,hy,eq⟩ := ((Φ).toPresheafFiber_eq_iff' (P := (O)) U x a b).mp h
  let t : V.left := y.left (default : Spec (.of Ω))
  let g : V.left ⟶ U.left := f.left
  have gt : g t = q := congrArg (fun k : (Φ).fiber.obj U ↦ k.left (default : Spec (.of Ω))) hy
  rw [← gt]
  apply etaleLocalMap_injective g t
  rw [g.germ_stalkMap_apply,g.germ_stalkMap_apply]
  exact congrArg (V.left.presheaf.germ ⊤ t trivial) eq

variable [IsAffine U.left]

abbrev affineLocalGermPoint : (⊤ : U.left.Opens) := ⟨q,trivial⟩

local notation "z" => affineLocalGermPoint s U x
local notation "𝔭" => ((isAffineOpen_top U.left).primeIdealOf z).asIdeal
local notation "A₀" => Γ(U.left,⊤)
local notation "Z₀" => U.left.presheaf.stalk q

theorem cartierLocalDenominators (a : (𝔭).primeCompl) :
    IsUnit ((Φ).toPresheafFiber U x (O) a.val) := by
  apply etaleRingGerm_isUnit_of_zariski
  exact (U.left.mem_basicOpen' a.val z).mp
    (((isAffineOpen_top U.left).mem_basicOpen_iff_notMem_primeIdealOf z a.val).mpr a.property)

/-- The ordinary local ring of a pointed affine étale neighbourhood maps
to the geometric ring; on sections it sends the Zariski germ to its étale germ. -/
def affineZariskiToEtaleGerm : Z₀ →+* etaleCartierRingGerm s := by
  let : Algebra A₀ Z₀ := TopCat.Presheaf.algebra_section_stalk U.left.presheaf z
  let g : A₀ →+* etaleCartierRingGerm s := ((Φ).toPresheafFiber U x (O)).hom
  have : IsLocalization (𝔭).primeCompl Z₀ := (isAffineOpen_top U.left).isLocalization_stalk z
  exact IsLocalization.lift (g := g) (cartierLocalDenominators s U x)

@[simp] theorem affineZariskiToEtaleGerm_germ (a : A₀) :
    affineZariskiToEtaleGerm s U x (U.left.presheaf.germ ⊤ q trivial a) = (Φ).toPresheafFiber U x (O) a := by
  let : Algebra A₀ Z₀ := TopCat.Presheaf.algebra_section_stalk U.left.presheaf z
  let g : A₀ →+* etaleCartierRingGerm s := ((Φ).toPresheafFiber U x (O)).hom
  have : IsLocalization (𝔭).primeCompl Z₀ := (isAffineOpen_top U.left).isLocalization_stalk z
  exact IsLocalization.lift_eq (S := Z₀) (g := g) (cartierLocalDenominators s U x) a

theorem affineZariskiToEtaleGerm_injective : Function.Injective (affineZariskiToEtaleGerm s U x) := by
  let : Algebra A₀ Z₀ := TopCat.Presheaf.algebra_section_stalk U.left.presheaf z
  let g : A₀ →+* etaleCartierRingGerm s := ((Φ).toPresheafFiber U x (O)).hom
  have : IsLocalization (𝔭).primeCompl Z₀ := (isAffineOpen_top U.left).isLocalization_stalk z
  exact (IsLocalization.lift_injective_iff (S := Z₀) (g := g) (cartierLocalDenominators s U x)).mpr
    (fun a b ↦ (etaleRingGerm_eq_iff_zariski s U x a b).symm)

/-- Domains on the ordinary local rings of the pointed étale
neighbourhoods give a domain on the actual geometric local ring. -/
theorem etaleRingGerm_domain_of_neighbourhoods
    (domains : ∀ (V : X.Etale) (y : (Φ).fiber.obj V),
      IsDomain (V.left.presheaf.stalk (y.left (default : Spec (.of Ω))))) :
    IsDomain (etaleCartierRingGerm s) := by
  have : Nontrivial (etaleCartierRingGerm s) := (etaleRingGermEvaluation s).hom.domain_nontrivial
  have : NoZeroDivisors (etaleCartierRingGerm s) := by
    constructor
    intro a b h
    obtain ⟨V,y,v,w,rfl,rfl⟩ := (Φ).toPresheafFiber_jointly_surjective₂ (P := (O)) a b
    let t : V.left := y.left (default : Spec (.of Ω))
    have := domains V y
    have hv : V.left.presheaf.germ ⊤ t trivial (v*w) = V.left.presheaf.germ ⊤ t trivial 0 :=
      (etaleRingGerm_eq_iff_zariski s V y _ _).mp (by simpa only [map_zero,map_mul] using h)
    rw [map_zero,map_mul,mul_eq_zero] at hv
    rcases hv with h | h
    · left
      exact ((etaleRingGerm_eq_iff_zariski s V y v 0).mpr (h.trans (map_zero _).symm)).trans (map_zero _)
    · right
      exact ((etaleRingGerm_eq_iff_zariski s V y w 0).mpr (h.trans (map_zero _).symm)).trans (map_zero _)
  exact NoZeroDivisors.to_isDomain _

end DimensionGrowth.EtaleCompactSections
