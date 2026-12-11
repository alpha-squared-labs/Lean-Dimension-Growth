/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGaloisStalk
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalkGalois
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleProPFieldDescent

/-! Descent of sections of a module sheaf over a field from its geometric
stalk with absolute Galois action. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.AffineEtaleStalk
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K : Type) [Field K] {Λ : Type} [CommRing Λ]
local notation "S" => Spec (CommRingCat.of K)
local notation "Ω" => SeparableClosure K
local notation "Φ" => Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
local notation "B" => baseObject S
local notation "J" => (S).smallEtaleTopology
local notation "M" => ModuleCat.{0} Λ
variable (F : Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology (ModuleCat.{0} Λ))

def fieldBasePoint : (Φ).fiber.obj B :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) (Category.comp_id _)

private theorem basePoint_unique (t : (Φ).fiber.obj B) : t = fieldBasePoint K := by
  apply Over.OverMorphism.ext
  have h := Over.w t
  change t.left ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) at h
  exact (Category.comp_id _).symm.trans h

/-- The canonical map from sections over the field to the geometric stalk. -/
def fieldGlobalGerm : F.obj.obj (op B) ⟶ (Φ).sheafFiber.obj F :=
  (Φ).toPresheafFiber B (fieldBasePoint K) F.obj

theorem fieldGerm_injective_of_subsingleton {V : (S).Etale} [Subsingleton V.left] (v : (Φ).fiber.obj V) :
    Function.Injective ((Φ).toPresheafFiber V v F.obj) := by
  intro a b eq
  obtain ⟨W,h,w,_,same⟩ := ((Φ).toPresheafFiber_eq_iff' (P := F.obj) V v a b).mp eq
  have cover : Sieve.generate (Presieve.singleton h) ∈ (J) V := by
    apply (covering_iff _).mpr
    intro x
    let t : Spec (.of Ω) ⟶ W.left := w.left
    exact ⟨W,h,t default,Sieve.le_generate _ _ _ (Presieve.singleton_self _),Subsingleton.elim _ _⟩
  let sh := (sheafCompose J (forget M)).obj F
  have sheaf := (isSheaf_iff_isSheaf_of_type J _).mp sh.property
  exact Presieve.isSeparatedFor_singleton.mp ((sheaf.isSheafFor _ cover).isSeparatedFor) same

private theorem pointMap_galoisPoint (L : FiniteGaloisIntermediateField K Ω) (σ : Gal(Ω/K)) :
    ((pointMap (RingHom.id K) σ).hom.app (galoisObject K L) (galoisPoint K L)) =
      (Φ).fiber.map (deck K L (σ.restrictNormal L)) (galoisPoint K L) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg (fun g : L →+* Ω ↦ Spec.map (CommRingCat.ofHom g))
  apply RingHom.ext
  intro a
  exact (σ.restrictNormal_commutes L a).symm

/-- A geometric-stalk element comes from a unique global section
exactly when it is fixed by every absolute Galois automorphism. -/
theorem fieldGlobalGerm_fixed_iff (a : ((Φ).sheafFiber (A := M)).obj F) :
    (∀ σ : Gal(Ω/K), ((pointMap (RingHom.id K) σ).sheafFiber (A := M)).app F a = a) ↔
      ∃! b, fieldGlobalGerm K F b = a := by
  constructor
  · intro fixed
    obtain ⟨U,u,z,hz⟩ := (Φ).toPresheafFiber_jointly_surjective (P := F.obj) a
    obtain ⟨L,h,hh⟩ := exists_pointed_galois_neighbourhood K U u
    let T := galoisObject K L
    let y := F.obj.map h.op z
    have hy : (Φ).toPresheafFiber T (galoisPoint K L) F.obj y = a := by
      rw [show y = F.obj.map h.op z from rfl,(Φ).toPresheafFiber_w_apply,hh,hz]
    have : Subsingleton T.left := inferInstanceAs (Subsingleton (Spec (.of L)))
    have invariant (g : Gal(L/K)) : F.obj.map (deck K L g).op y = y := by
      obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω g
      apply fieldGerm_injective_of_subsingleton K F (galoisPoint K L)
      rw [(Φ).toPresheafFiber_w_apply]
      have eq := ConcreteCategory.congr_hom (pointMap_germ (pointMap (RingHom.id K) σ) F.obj T (galoisPoint K L)) y
      rw [pointMap_galoisPoint] at eq
      exact eq.symm.trans ((congrArg (((pointMap (RingHom.id K) σ).sheafFiber (A := M)).app F) hy).trans ((fixed σ).trans hy.symm))
    let forget := sheafCompose J (forget₂ M AddCommGrpCat.{0})
    obtain ⟨b,hb,_⟩ := descend_invariant_section K L (forget.obj F) y invariant
    have hb' := (Φ).toPresheafFiber_w_apply (toBase T) (galoisPoint K L) F.obj b
    rw [basePoint_unique K ((Φ).fiber.map (toBase T) (galoisPoint K L))] at hb'
    refine ⟨b,hb'.symm.trans ((congrArg ((Φ).toPresheafFiber T (galoisPoint K L) F.obj) hb).trans hy),?_⟩
    have : Subsingleton (B).left := inferInstanceAs (Subsingleton (Spec (.of K)))
    intro b' eq
    apply fieldGerm_injective_of_subsingleton K F (fieldBasePoint K)
    exact eq.trans (hy.symm.trans ((congrArg ((Φ).toPresheafFiber T (galoisPoint K L) F.obj) hb.symm).trans hb'))
  · rintro ⟨b,rfl,_⟩ σ
    have h := ConcreteCategory.congr_hom (pointMap_germ (pointMap (RingHom.id K) σ) F.obj B (fieldBasePoint K)) b
    rwa [basePoint_unique K ((pointMap (RingHom.id K) σ).hom.app B (fieldBasePoint K))] at h

/-- The fixed submodule of the geometric stalk with its absolute Galois action. -/
def fieldStalkInvariants : Submodule Λ (((Φ).sheafFiber (A := M)).obj F) where
  carrier := {a | ∀ σ : Gal(Ω/K), ((pointMap (RingHom.id K) σ).sheafFiber (A := M)).app F a = a}
  zero_mem' _ := map_zero _
  add_mem' ha hb σ := by rw [map_add,ha σ,hb σ]
  smul_mem' r a ha σ := by rw [map_smul,ha σ]

/-- Global sections on Spec K are the invariant geometric stalk, for
any field and every module sheaf. -/
def fieldSectionsInvariants : F.obj.obj (op B) ≃ₗ[Λ] fieldStalkInvariants K F := by
  have : Subsingleton (B).left := inferInstanceAs (Subsingleton (Spec (.of K)))
  have inj : Function.Injective (fieldGlobalGerm K F) := fieldGerm_injective_of_subsingleton K F (fieldBasePoint K)
  let m := (fieldGlobalGerm K F).hom.codRestrict (fieldStalkInvariants K F)
    fun b ↦ (fieldGlobalGerm_fixed_iff K F _).mpr ⟨b,rfl,fun t ht ↦ inj ht⟩
  refine LinearEquiv.ofBijective m ⟨fun x y eq ↦ inj (congrArg Subtype.val eq),?_⟩
  intro a
  obtain ⟨b,hb,_⟩ := (fieldGlobalGerm_fixed_iff K F a.val).mp a.property
  exact ⟨b,Subtype.ext hb⟩

/-- Over a field with pro-p absolute Galois group, H^q(X,F) is the
fixed part of the geometric stalk of R^q f_*F for p invertible in the
coefficient ring. -/
@[no_expose] def proP_cohomologyInvariants (p : ℕ) [Fact p.Prime] (unit : IsUnit (p : Λ))
    (wild : ∀ U : OpenNormalSubgroup (Gal(Ω/K)), IsPGroup p (Gal(Ω/K) ⧸ U.toSubgroup))
    {X : Scheme.{0}} (f : X ⟶ S) (A : Sheaf X.smallEtaleTopology M) (q : ℕ) :
    ((((sheafSections X.smallEtaleTopology M).obj (op (baseObject X))).rightDerived q).obj A) ≃ₗ[Λ]
      fieldStalkInvariants K (((EtaleBaseChange.push f Λ).rightDerived q).obj A) :=
  ((proP_higherPushSections K p unit wild f q).app A).toLinearEquiv.symm.trans
    (fieldSectionsInvariants K _)

end DimensionGrowth.EtaleField
