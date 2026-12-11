/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldHilbert90
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.GroupTheory.PGroup

/-! The field descent in SGA 7 I, Exposé I, 4.2(ii)(c).
Over a field with pro-p absolute Galois group, local lifts of sections
can be averaged on a finite Galois cover for coefficients in which p
is invertible. This proves exactness on the full small étale site. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] (K : Type) [Field K]
local notation "S" => Spec (CommRingCat.of K)
local notation "J" => (S).smallEtaleTopology
local notation "B" => baseObject S
local notation "M" => ModuleCat.{0} R
local notation "Γabs" => Gal(SeparableClosure K / K)
local notation:max "sectionsOf" V:arg => (sheafSections (Scheme.smallEtaleTopology V) M).obj (op (baseObject V))
local notation "sections" => sectionsOf S

/-- Restriction to a finite Galois subextension of the separable closure
exhibits its automorphism group as a finite continuous quotient. -/
theorem finiteGalois_isPGroup (p : ℕ)
    (wild : ∀ U : OpenNormalSubgroup Γabs, IsPGroup p (Γabs ⧸ U.toSubgroup))
    (L : FiniteGaloisIntermediateField K (SeparableClosure K)) : IsPGroup p (Gal(L/K)) := by
  let f : Γabs →* Gal(L/K) := AlgEquiv.restrictNormalHom L
  have opn : IsOpen (f.ker : Set Γabs) :=
    (isOpen_discrete ({1} : Set (Gal(L/K)))).preimage
      (InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField)
  let U : OpenNormalSubgroup Γabs := ⟨⟨f.ker,opn⟩,inferInstance⟩
  exact (wild U).of_equiv (QuotientGroup.quotientKerEquivOfSurjective f
    (AlgEquiv.restrictNormalHom_surjective (SeparableClosure K)))

/-- An epimorphism of étale module sheaves over a field with pro-p
absolute Galois group is surjective on global sections. -/
theorem proP_sections_surjective (p : ℕ) [Fact p.Prime] (unit : IsUnit (p:R))
    (wild : ∀ U : OpenNormalSubgroup Γabs, IsPGroup p (Γabs ⧸ U.toSubgroup))
    {E Q : Sheaf J M} (π : E ⟶ Q) [Epi π] : Function.Surjective (π.hom.app (op B)) := by
  classical
  let forget := sheafCompose J (forget₂ M AddCommGrpCat.{0})
  have : Sheaf.IsLocallySurjective π := (Sheaf.isLocallySurjective_iff_epi' (φ:=π)).mpr inferInstance
  have : Epi (forget.map π) := (Sheaf.isLocallySurjective_iff_epi' (φ:=forget.map π)).mp
    ⟨fun y ↦ Presheaf.imageSieve_mem J π.hom y⟩
  intro b
  obtain ⟨L,x,hx⟩ := liftOnGalois K (forget.map π) b
  let T := galoisObject K L
  let G := Gal(L/K)
  have : Finite G := inferInstanceAs (Finite (Gal(L/K)))
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨a,card⟩ := (finiteGalois_isPGroup K p wild L).exists_card_eq
  have size : IsUnit (Fintype.card G : R) := by
    rw [← Nat.card_eq_fintype_card,card,Nat.cast_pow]
    exact unit.pow a
  let u := size.unit
  let act (g : G) := (E.obj.map (deck K L g).op).hom
  let v (g : G) := act g x
  let z : E.obj.obj (op T) := (↑u⁻¹ : R) • ∑ g,v g
  have mul (g h : G) : act g (v h) = v (g*h) := by
    change E.obj.map _ (E.obj.map _ x) = E.obj.map _ x
    rw [deck_mul,op_comp,Functor.map_comp_apply]
  have fixed (g : G) : act g z = z := by
    change act g ((↑u⁻¹ : R) • ∑ h,v h) = _
    rw [map_smul,map_sum]
    simp only [mul]
    rw [Function.Bijective.sum_comp (Group.mulLeft_bijective g) v]
  have img (g : G) : π.hom.app (op T) (v g) = Q.obj.map (toBase T).op b :=
    (π.hom.naturality_apply (deck K L g).op x).trans
      ((congrArg (Q.obj.map (deck K L g).op) hx).trans (section_fixed K L (forget.obj Q) b g))
  have hz : π.hom.app (op T) z = Q.obj.map (toBase T).op b := by
    change (π.hom.app (op T)).hom ((↑u⁻¹ : R) • ∑ g,v g) = _
    rw [map_smul,map_sum]
    change (↑u⁻¹ : R) • ∑ g, (π.hom.app (op T)) (v g) = _
    simp only [img,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul R,smul_smul]
    change (↑u⁻¹ * ↑u : R) • _ = _
    simp
  obtain ⟨t,ht,_⟩ := descend_invariant_section K L (forget.obj E) z fixed
  refine ⟨t,galoisRestriction_injective K L (forget.obj Q) ?_⟩
  exact (π.hom.naturality_apply (toBase T).op t).symm.trans ((congrArg (π.hom.app _) ht).trans hz)

/-- Exactness of global sections on the small étale site of K. -/
theorem proP_sections_exact (p : ℕ) [Fact p.Prime] (unit : IsUnit (p:R))
    (wild : ∀ U : OpenNormalSubgroup Γabs, IsPGroup p (Γabs ⧸ U.toSubgroup)) :
    (sections).PreservesHomology := by
  have : PreservesFiniteLimits (sections) := inferInstanceAs (PreservesFiniteLimits
    (sheafToPresheaf J M ⋙ (evaluation _ _).obj (op B)))
  have : (sections).PreservesEpimorphisms := ⟨fun π _ ↦
    (ModuleCat.epi_iff_surjective _).mpr (proP_sections_surjective K p unit wild π)⟩
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- All positive right derived functors of global sections vanish on
actual module sheaves over the field. -/
theorem proP_field_cohomology (p : ℕ) [Fact p.Prime] (unit : IsUnit (p:R))
    (wild : ∀ U : OpenNormalSubgroup Γabs, IsPGroup p (Γabs ⧸ U.toSubgroup))
    (F : Sheaf J M) (n : ℕ) : IsZero (((sections).rightDerived (n+1)).obj F) := by
  have : (sections).PreservesHomology := proP_sections_exact K p unit wild
  let I := InjectiveResolution.of F
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj (sections) (n+1))
  rw [HomologicalComplex.homologyFunctor_obj, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  exact (I.exact_succ n).map (sections)

open EtaleBaseChange
/-- Over this field, global sections of the q-th higher direct image are
the q-th cohomology of the total space for every morphism, naturally in
the sheaf. -/
@[no_expose] def proP_higherPushSections (p : ℕ) [Fact p.Prime] (unit : IsUnit (p:R))
    (wild : ∀ U : OpenNormalSubgroup Γabs, IsPGroup p (Γabs ⧸ U.toSubgroup))
    {X : Scheme.{0}} (f : X ⟶ S) (q : ℕ) :
    (EtaleBaseChange.push f R).rightDerived q ⋙ sections ≅ (sectionsOf X).rightDerived q := by
  have : (sections).PreservesHomology := proP_sections_exact K p unit wild
  let e : (etaleBaseChange f).obj B ≅ baseObject X :=
    MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 S) f)) (Category.comp_id _)
  exact exactPostcomp (EtaleBaseChange.push f R) (sections) (sectionsOf X) ((sheafSections _ M).mapIso e.op.symm) q

/-- The geometric stalk of the higher direct image detects vanishing of
total-space cohomology, with no finiteness assumption on the sheaf. -/
theorem proP_vanishing_of_stalk (p : ℕ) [Fact p.Prime] (unit : IsUnit (p:R))
    (wild : ∀ U : OpenNormalSubgroup Γabs, IsPGroup p (Γabs ⧸ U.toSubgroup))
    {X : Scheme.{0}} (f : X ⟶ S) (F : Sheaf X.smallEtaleTopology M) (q : ℕ)
    (zero : IsZero ((EtaleLinearHom.geometricStalks S R (default : S)).obj
      (((EtaleBaseChange.push f R).rightDerived q).obj F))) :
    IsZero (((sectionsOf X).rightDerived q).obj F) := by
  have h : IsZero (((EtaleBaseChange.push f R).rightDerived q).obj F) := by
    apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
    intro x
    obtain rfl := Subsingleton.elim x (default : S)
    exact zero
  exact ((sections).map_isZero h).of_iso ((proP_higherPushSections K p unit wild f q).app F).symm

end DimensionGrowth.EtaleField
