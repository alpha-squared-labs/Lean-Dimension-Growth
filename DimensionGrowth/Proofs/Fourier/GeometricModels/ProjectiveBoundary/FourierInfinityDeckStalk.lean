/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityTranslations
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDeckStalkTransport
import Mathlib.Algebra.Group.AddChar

/-! Stalk action on the boundary of the compactified Artin–Schreier cover
in Katz–Laumon, Theorem 2.4.1, pp. 157–159. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-- Descent on a pullback acts trivially at a geometric point fixed as a
scheme morphism, for arbitrary sheaf coefficients admitting the stalk. -/
theorem fixedDeckPullbackStalk {X Y : Scheme.{0}} {Ω' : Type} [Field Ω'] [IsSepClosed Ω']
    {C : Type*} [Category* C] [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
    [HasWeakSheafify X.smallEtaleTopology C] (a : X ≅ X) (s : Spec (.of Ω') ⟶ X)
    (fixed : s ≫ a.hom = 𝟙 _ ≫ s) (f : X ⟶ Y) (over : a.hom ≫ f = f) (G : Sheaf Y.smallEtaleTopology C) :
    descendedDeckStalk a s (𝟙 _) fixed f over G = 𝟙 _ := by
  let u := 𝟙 (Scheme.pointSmallEtale (s ≫ f))
  have moves (V : Y.Etale) (z : (Scheme.pointSmallEtale (s ≫ f)).fiber.obj V) :
      (u.hom.app V z).left = 𝟙 _ ≫ z.left := (Category.id_comp _).symm
  let eqv := arithmeticPointStalkIso (A := C) s f (s ≫ f) rfl
  apply (cancel_epi (eqv.inv.app G)).mp
  refine Eq.trans ?_ (Category.comp_id (eqv.inv.app G)).symm
  have eq := descendedDeckStalk_arithmetic a s (𝟙 _) fixed f over (s ≫ f) rfl u moves G
  simpa only [u, GrothendieckTopology.Point.Hom.sheafFiber_id, NatTrans.id_app, Category.id_comp, eqv] using eq

variable {A : Type} [CommRing A] (p e : ℕ) [Fact p.Prime] [CharP A p]
    (hq : 2 ≤ p^e) (ξ : A) (y : Aˣ)
local notation "T" => AdjoinRoot (infinityFinitePolynomial (p^e) ξ y)
local notation "ι" => algebraMap A (T)
local notation "π" => Spec.algebraMap A (T)
variable (c : A) (hc : c^(p^e) = c)
local notation "D" => infinityFiniteDeck p e hq c hc ξ y
local notation "d" => Scheme.Spec.mapIso (D).toRingEquiv.toCommRingCatIso.op

theorem infinityDeck_over : (d).hom ≫ (π) = (π) := by
  change Spec.map (CommRingCat.ofHom (D).toRingEquiv.toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  apply congrArg (fun f : A →+* (T) => Spec.map (CommRingCat.ofHom f))
  ext a
  exact (D).commutes a

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (w : AdjoinRoot (infinityFinitePolynomial (p^e) ξ y) →+* Ω)
    (bd : w (algebraMap A (AdjoinRoot (infinityFinitePolynomial (p^e) ξ y)) ξ) = 0)
local notation "s" => Spec.map (CommRingCat.ofHom w)

include bd
omit [IsSepClosed Ω] in
theorem infinityDeck_fixedPoint : (s) ≫ (d).hom = 𝟙 _ ≫ (s) := by
  rw [Category.id_comp]
  change _ ≫ Spec.map (CommRingCat.ofHom (D).toRingEquiv.toRingHom) = _
  rw [← Spec.map_comp]
  apply congrArg (fun f : (T) →+* Ω => Spec.map (CommRingCat.ofHom f))
  change w.comp (D).toAlgHom.toRingHom = w
  rw [infinityFiniteDeck_toAlgHom]
  exact infinityFiniteTranslation_fixed p e hq c hc ξ y w bd

variable (Λ : Type) [CommRing Λ] (F : Sheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} Λ))

/-- Transport by the actual geometric deck automorphism acts trivially on
the boundary stalk of any sheaf pulled back from the base. -/
def infinityDeckStalk := descendedDeckStalk (d) (s) (𝟙 _) (infinityDeck_fixedPoint p e hq ξ y c hc w bd)
  (π) (infinityDeck_over p e hq ξ y c hc) F

theorem infinityDeckStalk_id : infinityDeckStalk p e hq ξ y c hc w bd Λ F = 𝟙 _ :=
  fixedDeckPullbackStalk (d) (s) (infinityDeck_fixedPoint p e hq ξ y c hc w bd) (π)
    (infinityDeck_over p e hq ξ y c hc) F

variable {k : Type} [Field k] [Fintype k] [Algebra k A]

/-- At a boundary point the full sum of deck operators weighted by a
zero-sum character vanishes, also over a finite non-field coefficient ring. -/
theorem infinityDeckStalk_characterSum (split : ∀ a : k, a^(p^e) = a) (ψ : AddChar k Λ)
    (sum_zero : ∑ a : k, ψ a = 0)
    (x : (Scheme.pointSmallEtale (s)).sheafFiber (A := ModuleCat.{0} Λ) |>.obj ((arithmeticPullback (π) (ModuleCat.{0} Λ)).obj F)) :
    ∑ a : k, ψ a • (infinityDeckStalk p e hq ξ y (algebraMap k A a)
      (by rw [← map_pow,split]) w bd Λ F) x = 0 := by
  simp only [infinityDeckStalk_id, ModuleCat.id_apply]
  rw [← Finset.sum_smul, sum_zero, zero_smul]

end DimensionGrowth.Fourier
