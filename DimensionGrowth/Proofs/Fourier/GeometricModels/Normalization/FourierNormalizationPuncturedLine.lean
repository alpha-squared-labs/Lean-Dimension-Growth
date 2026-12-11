/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationProjectiveCharts
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameCovers.RegularDivisorNormalization

/-! The actual complement of the finite roots and infinity is the
principal open of the original polynomial over the parameter base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Type} [CommRing S]
local notation "A₀" => Spec (.of (S[X]))
local notation "π₀" => Spec.algebraMap S (S[X])
local notation "O₀" g:arg => (show (A₀).Opens from PrimeSpectrum.basicOpen g)

/-- A monic separable polynomial gives a marked proper curve with the
prescribed principal open, over any algebra over a field. Around infinity
one removes the finite root scheme, which is closed by monicity. -/
theorem normalizationPuncturedLine_model (k : Type) [Field k] [Algebra k S] (g : S[X]) (mon : g.Monic)
    (sep : g.Separable) :
    ∃ (P : Scheme.{0}) (p : P ⟶ Spec (.of S)) (_ : IsProper p) (D : P.IdealSheafData)
      (_ : AlgebraicGeometry.IsReduced D.subscheme),
      normalizationMarkedLineCoordinates p D ∧
      ∃ e : (O₀ g).toScheme ≅ Scheme.Opens.toScheme (D.support.compl : P.Opens),
        e.hom ≫ (Scheme.Opens.ι (D.support.compl : P.Opens)) ≫ p=(O₀ g).ι ≫ (π₀) := by
  obtain ⟨P,p,proper,c,oc,cp,cover,inter⟩ := normalizationProjective_twoCharts k S
  let O : (A₀).Opens := O₀ g
  let u := O.ι ≫ c false
  let D := Scheme.IdealSheafData.vanishingIdeal u.opensRange.compl
  have supp : (D.support : Set P)=(Set.range u)ᶜ :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have range (x : P) : x ∈ Set.range u ↔ ∃ v : A₀, g ∉ v.asIdeal ∧ c false v=x := by
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v.1,v.2,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,rfl⟩
  let cut := normalizationChartCut (.of (S[X])) g
  let z := cut ≫ c false
  let Q := AdjoinRoot g
  have fin : IsFinite (z ≫ p) := by
    change IsFinite ((cut ≫ c false) ≫ p)
    rw [Category.assoc,cp]
    have eq : cut ≫ (π₀)=Spec.algebraMap S Q := by
      simp only [cut,normalizationChartCut,Spec.algebraMap,←Spec.map_comp]
      rfl
    rw [eq]
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr mon.finite_adjoinRoot)
  have : IsFinite z := IsFinite.of_comp z p
  let V : P.Opens := ⟨(Set.range z)ᶜ,z.isClosedMap.isClosed_range.isOpen_compl⟩
  have finiteRoot (v : A₀) : v ∈ Set.range cut ↔ g ∈ v.asIdeal := by
    change v ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {g}))) ↔ _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker,
      PrimeSpectrum.zeroLocus_span]
    change ({g}:Set (S[X])) ⊆ v.asIdeal ↔ g ∈ v.asIdeal
    exact Set.singleton_subset_iff
  have absent (x : P) (hx : x ∈ V) : x ∈ Set.range u ↔ x ∈ Set.range (c false) := by
    rw [range]
    constructor
    · rintro ⟨v,_,hv⟩; exact ⟨v,hv⟩
    · rintro ⟨v,rfl⟩
      refine ⟨v,fun h ↦ hx ?_,rfl⟩
      obtain ⟨a,ha⟩ := (finiteRoot v).mpr h
      exact ⟨a,by change c false (cut a)=_; rw [ha]⟩
  have coords : normalizationMarkedLineCoordinates p D := by
    intro x
    by_cases hx : x ∈ Set.range (c false)
    · obtain ⟨t,ht⟩ := hx
      refine ⟨A₀,c false,oc false,t,ht,𝟙 _,inferInstance,g,mon,sep,by simp [cp],?_⟩
      rw [supp,TameCovers.coe_support_ker_specMap_quotient]
      ext v
      change c false v ∉ Set.range u ↔ v ∈ PrimeSpectrum.zeroLocus {g}
      rw [range,PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff]
      constructor
      · intro h; by_contra hv; exact h ⟨v,hv,rfl⟩
      · rintro hv ⟨t,ht,eq⟩
        exact ht (by rwa [(c false).isOpenEmbedding.injective eq])
    · obtain ⟨i,t,ht⟩ := cover x
      cases i with
      | false => exact (hx ⟨t,ht⟩).elim
      | true =>
        have hxV : x ∈ V := by
          rintro ⟨y,hy⟩; exact hx ⟨cut y,hy⟩
        let B : (A₀).Opens := c true ⁻¹ᵁ V
        have htB : t ∈ B := by change c true t ∈ V; rw [ht]; exact hxV
        refine ⟨B.toScheme,B.ι ≫ c true,inferInstance,⟨t,htB⟩,ht,B.ι,inferInstance,
          Polynomial.X,monic_X,separable_X,by rw [Category.assoc,cp],?_⟩
        rw [supp,TameCovers.coe_support_ker_specMap_quotient]
        ext v
        change c true v.1 ∉ Set.range u ↔ v.1 ∈ PrimeSpectrum.zeroLocus {Polynomial.X}
        rw [absent _ v.2,inter,PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff,not_not]
        rfl
  refine ⟨P,p,proper,D,Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _,coords,?_⟩
  let J := (Scheme.Opens.ι (D.support.compl : P.Opens))
  have images : Set.range u=Set.range J := by rw [Scheme.Opens.range_ι]; change _=(D.support : Set P)ᶜ; rw [supp,compl_compl]
  let e := IsOpenImmersion.isoOfRangeEq u J images
  refine ⟨e,?_⟩
  change e.hom ≫ J ≫ p=_
  rw [←Category.assoc,IsOpenImmersion.isoOfRangeEq_hom_fac]
  exact (Category.assoc _ _ _).trans (congrArg (O.ι ≫ ·) (cp false))

end DimensionGrowth.Fourier
