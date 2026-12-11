/-
Portions copyright (c) 2026 The Tau Ceti contributors.
Released under Apache 2.0 license as described in the Tau Ceti LICENSE file.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitIntegralExtension
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteGeometricSection
import TauCeti.RingTheory.Henselian.Idempotent
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Ideal.Quotient.Radical

/-! Finite schemes over a strictly local base. The decomposition of the finite
algebra adapts Tau Ceti's Henselian/FiniteDecomposition (Stacks 03QJ) to the
henselian pair on an integral algebra constructed for the parameter trait. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleNearbyCycles
namespace DimensionGrowth.EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The quotient maps to the strictly local factors give a bijection, including
for the zero algebra, where the family of factors is empty. -/
theorem finiteStrictLocalFactors (R S : Type) [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (ResidueField R)] [CommRing S] [Algebra R S] [Module.Finite R S] :
    ∃ (ι : Type) (_ : Finite ι) (J : ι → Ideal S),
      (∀ i, ∃ _ : HenselianLocalRing (S ⧸ J i), IsSepClosed (ResidueField (S ⧸ J i))) ∧
      Function.Bijective (RingHom.pi fun i ↦ Ideal.Quotient.mk (J i)) := by
  classical
  let I := ((maximalIdeal R).map (algebraMap R S)).radical
  have : HenselianRing S ((maximalIdeal R).map (algebraMap R S)) := henselianMappedIdeal R S
  have : HenselianRing S I := inferInstanceAs (HenselianRing S (Ideal.radical _))
  have : IsArtinianRing (S ⧸ I) := Ideal.isArtinianRing_quotient_radical_map_maximalIdeal
  have : IsReduced (S ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).1 (Ideal.radical_isRadical _)
  let ι := MaximalSpectrum (S ⧸ I)
  let : Fintype ι := Fintype.ofFinite ι
  let K (i : ι) := (S ⧸ I) ⧸ i.asIdeal
  let (i : ι) : Field (K i) := Ideal.Quotient.field i.asIdeal
  let E : (S ⧸ I) ≃+* ∀ i, K i := (IsArtinianRing.equivPi (S ⧸ I)).toRingEquiv
  let e (i : ι) := E.symm (Pi.single i 1)
  have he : CompleteOrthogonalIdempotents e :=
    (CompleteOrthogonalIdempotents.single (R := K)).map E.symm.toRingHom
  obtain ⟨f, ⟨hf, hfe⟩, -⟩ := he.existsUnique_lift_of_henselianRing
  let J (i : ι) : Ideal S := Ideal.span {1 - f i}
  refine ⟨ι,inferInstance,J,?_,hf.bijective_pi⟩
  intro i
  have hE (j : ι) : E (Ideal.Quotient.mk I (f j)) = Pi.single j 1 := by
    rw [hfe, E.apply_symm_apply]
  obtain ⟨hNontriv, hIdem⟩ :=
    hf.nontrivial_and_trivial_idempotents_quotient HenselianRing.jac E hE i
  let T := S ⧸ J i
  have h : HenselianLocalRing T := henselianFiniteConnected R T hIdem
  have : Algebra.IsIntegral R (ResidueField T) := Algebra.IsIntegral.trans T
  have : Algebra.IsIntegral (ResidueField R) (ResidueField T) := Algebra.IsIntegral.tower_top R
  exact ⟨h,Algebra.IsAlgebraic.isSepClosed (F := ResidueField R)⟩

/-- Over a strictly henselian local ring every surjective étale morphism
has a section through a point of its closed fibre. -/
theorem strictLocal_etaleSection (T : CommRingCat.{0}) [HenselianLocalRing T] [IsSepClosed (ResidueField T)]
    {Y : Scheme.{0}} (u : Y ⟶ Spec T) [Etale u] (surj : Function.Surjective u) :
    ∃ l : Spec T ⟶ Y, l ≫ u = 𝟙 _ := by
  let p := HenselianPoint.localClosedPoint T
  obtain ⟨w,hw⟩ := surj (p default)
  obtain ⟨v,hv,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed u p w hw
  obtain ⟨l,hl,_⟩ := HenselianPoint.existsUnique_lift_localClosedPoint T u v hv
  exact ⟨l,hl.1⟩

/-- Arbitrary finite schemes over a strictly local ring split surjective
étale covers, even along nonreduced or ramified components. -/
theorem finiteStrictLocal_etaleSection (A B : CommRingCat.{0}) [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] [Algebra A B] [Module.Finite A B]
    {Y : Scheme.{0}} (u : Y ⟶ Spec B) [Etale u] (surj : Function.Surjective u) :
    ∃ l : Spec B ⟶ Y, l ≫ u = 𝟙 _ := by
  classical
  obtain ⟨ι,fin,J,loc,bij⟩ := finiteStrictLocalFactors A B
  let : Fintype ι := Fintype.ofFinite ι
  let Q (i : ι) := CommRingCat.of (B ⧸ J i)
  let d (i : ι) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J i)))
  let e := RingEquiv.ofBijective _ bij
  let c : Spec B ⟶ Spec (.of (∀ i, Q i)) := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  have : Surjective u := ⟨surj⟩
  have lift (i : ι) : ∃ b : Spec (Q i) ⟶ Y, b ≫ u = d i := by
    obtain ⟨ht,hs⟩ := loc i
    let v := pullback.snd u (d i)
    obtain ⟨l,hl⟩ := strictLocal_etaleSection (Q i) v (Scheme.Hom.surjective v)
    exact ⟨l ≫ pullback.fst u (d i),by rw [Category.assoc,pullback.condition,← Category.assoc,hl,Category.id_comp]⟩
  choose b hb using lift
  let h := asIso (sigmaSpec Q)
  refine ⟨c ≫ h.inv ≫ Sigma.desc b,?_⟩
  have eq : Sigma.desc b ≫ u = h.hom ≫ Spec.map (CommRingCat.ofHom e.toRingHom) := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc,hb]
    change _ = Sigma.ι _ _ ≫ sigmaSpec Q ≫ _
    rw [← Category.assoc,ι_sigmaSpec,← Spec.map_comp]
    rfl
  rw [Category.assoc,Category.assoc,eq,h.inv_hom_id_assoc]
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp,← Spec.map_id]
  apply congrArg Spec.map
  ext b
  exact e.symm_apply_apply b
end DimensionGrowth.EtaleBaseChange
