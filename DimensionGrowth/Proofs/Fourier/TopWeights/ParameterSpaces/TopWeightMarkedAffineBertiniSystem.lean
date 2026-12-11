/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniCoverSection

/-! Retain the marked linear system in the proof of the Stacks project's
formalization of 0G4F in BertiniPrimeThroughPoints. Its algebraic
construction of the three sections works over any field. Keeping the
system itself allows its sections to be tested simultaneously on a cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Bertini Stacks.Bertini.AffineFamily
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- Over an arbitrary field, a geometrically irreducible affine variety of
dimension at least two has a finite-dimensional Bertini linear system
vanishing on a prescribed finite set of closed points. Every section of
the system vanishes on the marked scheme-theoretic points. -/
theorem exists_markedAffineBertiniSystem (k R : Type) [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] (geom : GeometricallyIrreducible (structureMap k R))
    (hdim : 2 ≤ ringKrullDim R) (s : Finset (Ideal R)) (hs : ∀ m ∈ s, m.IsMaximal) :
    ∃ (V : Submodule k (AffineFamily.sections k R)) (_ : FiniteDimensional k V),
      Nonempty (family V).Hypotheses ∧
      ∀ (w : V) (m : Ideal R), m ∈ s → (toSections R).symm (w : AffineFamily.sections k R) ∈ m := by
  classical
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hmax : ∀ m : Ideal R, m.IsMaximal → 2 ≤ m.height := by
    intro m hm
    have := (Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim
      k R).1 m
    rw [this] at hdim
    have h2 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ (m.height : WithBot ℕ∞) := hdim
    exact WithBot.coe_le_coe.mp h2
  have hne_bot : ∀ m : Ideal R, m.IsMaximal → m ≠ ⊥ := by
    rintro m hm rfl
    have := hmax ⊥ hm
    rw [Ideal.height_bot] at this
    exact absurd this (by decide)
  -- the ideal of the finite set of closed points, and a nonzero element of it
  set I : Ideal R := s.inf id with hIdef
  obtain ⟨e, heI, he0⟩ : ∃ e ∈ I, e ≠ 0 := by
    have hprod : (∏ m ∈ s, m) ≠ ⊥ := by
      rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
      exact fun m hm => by rw [Ideal.zero_eq_bot]; exact hne_bot m (hs m hm)
    obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hprod
    exact ⟨e, Ideal.prod_le_inf he, he0⟩
  -- a closed point outside `V(e)`
  obtain ⟨m₀, hm₀, hem₀⟩ : ∃ m₀ : Ideal R, m₀.IsMaximal ∧ e ∉ m₀ := by
    have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
    by_contra! h
    have hjac : e ∈ (⊥ : Ideal R).jacobson :=
      Submodule.mem_sInf.mpr fun J hJ => h J hJ.2
    rw [IsJacobsonRing.out' (⊥ : Ideal R) Ideal.isPrime_bot.isRadical] at hjac
    exact he0 hjac
  obtain ⟨a, ham₀, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne_bot m₀ hm₀)
  -- `b ∈ m₀` outside every minimal prime of `(a)`
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {a})
  obtain ⟨b, hbm₀, hb⟩ : ∃ b ∈ m₀, ∀ p ∈ (Ideal.span {a}).minimalPrimes, b ∉ p := by
    by_contra! h
    have hsub : (m₀ : Set R) ⊆ ⋃ p ∈ (↑hfin.toFinset : Set (Ideal R)), (p : Set R) := by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := h x hx
      exact Set.mem_biUnion (by simpa using hp) hxp
    obtain ⟨p, hp, hm₀p⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun p hp _ _ => ((Set.Finite.mem_toFinset hfin).mp hp).isPrime)).mp hsub
    have hp' := (Set.Finite.mem_toFinset hfin).mp hp
    have hpm₀ : p = m₀ := (hm₀.eq_of_le hp'.isPrime.ne_top hm₀p).symm
    have : (Ideal.span {a}).IsPrincipal := ⟨⟨a, rfl⟩⟩
    have h1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp'
    rw [hpm₀] at h1
    exact absurd ((hmax m₀ hm₀).trans h1) (by norm_num)
  -- a minimal prime `𝔯` of `(a, b)` inside `m₀`
  obtain ⟨r, hr, hrm₀⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {a, b})
    (J := m₀) (Ideal.span_le.mpr (Set.insert_subset ham₀ (Set.singleton_subset_iff.mpr hbm₀)))
  have hrprime : r.IsPrime := hr.isPrime
  have har : a ∈ r := hr.1.2 (Ideal.subset_span (by simp))
  have hbr : b ∈ r := hr.1.2 (Ideal.subset_span (by simp))
  have her : e ∉ r := fun h => hem₀ (hrm₀ h)
  have hr2 : r.height = 2 := by
    refine le_antisymm ?_ ?_
    · have := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := {a, b})
        (p := r) (by simpa using hr)
      exact this.trans (by exact_mod_cast Finset.card_le_two)
    · obtain ⟨p, hp, hpr⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {a}) (J := r)
        (Ideal.span_le.mpr (by simpa using har))
      have := hp.isPrime
      have hap : a ∈ p := hp.1.2 (Ideal.subset_span rfl)
      have hp1 : 1 ≤ p.height := by
        rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
        rintro rfl
        exact ha0 hap
      have hlt : p.height < r.height :=
        Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hpr (fun h => hb p hp (h ▸ hbr)))
      have := Order.add_one_le_of_lt (hp1.trans_lt hlt)
      exact this
  -- the linear system: generators of `I`, together with `e`, `a e` and `b e`
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian I : I.FG)
  let S : Set R := ↑G ∪ {e, a * e, b * e}
  have hSI : S ⊆ I := by
    rintro x (hx | rfl | rfl | rfl)
    · rw [← hG]
      exact Ideal.subset_span hx
    · exact heI
    · exact I.mul_mem_left a heI
    · exact I.mul_mem_left b heI
  have hSfin : S.Finite := G.finite_toSet.union (by simp)
  let V : Submodule k (AffineFamily.sections k R) := Submodule.span k (sectionsImage (k := k) S)
  have : FiniteDimensional k V := FiniteDimensional.span_of_finite k (hSfin.image _)
  let D := family V
  let vec : ∀ x ∈ S, D.V := fun x hx => ⟨toSections R x, Submodule.subset_span ⟨x, hx, rfl⟩⟩
  have hvec : ∀ x (hx : x ∈ S) (y : PrimeSpectrum R),
      y ∈ D.divisorSet (vec x hx) ↔ x ∈ y.asIdeal := by
    intro x hx y
    refine (mem_divisorSet_family V (vec x hx) y).trans ?_
    change (toSections R).symm (toSections R x) ∈ y.asIdeal ↔ _
    rw [RingEquiv.symm_apply_apply]
  have heS : e ∈ S := Or.inr (Set.mem_insert _ _)
  have haeS : a * e ∈ S := Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hbeS : b * e ∈ S := Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  let Z : TopologicalSpace.IrreducibleCloseds D.X :=
    PrimeSpectrum.irreducibleClosedsOfPrime ⟨r, hrprime⟩
  have hrZ : (⟨r, hrprime⟩ : PrimeSpectrum R) ∈ (Z : Set D.X) := fun _ h => h
  -- hypothesis (3)
  have hZcomp : Maximal (fun W : TopologicalSpace.IrreducibleCloseds D.X =>
      (W : Set D.X) ⊆ D.divisorSet (vec (a * e) haeS) ∩ D.divisorSet (vec (b * e) hbeS)) Z := by
    refine ⟨fun x hx => ?_, fun W hW hZW => ?_⟩
    · have hrx : (r : Set R) ⊆ x.asIdeal := hx
      exact ⟨(hvec _ haeS x).mpr (x.asIdeal.mul_mem_right e (hrx har)),
        (hvec _ hbeS x).mpr (x.asIdeal.mul_mem_right e (hrx hbr))⟩
    · let W' : TopologicalSpace.IrreducibleCloseds (PrimeSpectrum R) := W
      have hqprime : (PrimeSpectrum.vanishingIdeal (W' : Set (PrimeSpectrum R))).IsPrime :=
        PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp W'.isIrreducible
      have hgen := genericPoint_mem_irreducibleCloseds W'
      have hrW : (⟨r, hrprime⟩ : PrimeSpectrum R) ∈ (W' : Set (PrimeSpectrum R)) := hZW hrZ
      have hqr : PrimeSpectrum.vanishingIdeal (W' : Set (PrimeSpectrum R)) ≤ r :=
        fun f hf => (PrimeSpectrum.mem_vanishingIdeal _ _).mp hf _ hrW
      have hae := (hvec _ haeS _).mp (hW hgen).1
      have hbe := (hvec _ hbeS _).mp (hW hgen).2
      have key : ∀ x, x * e ∈ PrimeSpectrum.vanishingIdeal (W' : Set (PrimeSpectrum R)) →
          x ∈ PrimeSpectrum.vanishingIdeal (W' : Set (PrimeSpectrum R)) := fun x hx =>
        (hqprime.mem_or_mem hx).resolve_right fun h => her (hqr h)
      have hrq : r ≤ PrimeSpectrum.vanishingIdeal (W' : Set (PrimeSpectrum R)) :=
        hr.2 ⟨hqprime, Ideal.span_le.mpr (Set.insert_subset (key a hae)
          (Set.singleton_subset_iff.mpr (key b hbe)))⟩ hqr
      intro x hx
      change (r : Set R) ⊆ (x : PrimeSpectrum R).asIdeal
      intro f hf
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp (hrq hf) x hx
  have hZnot : ¬ (Z : Set D.X) ⊆ D.divisorSet (vec e heS) :=
    fun h => her ((hvec _ heS _).mp (h hrZ))
  have hZcodim : codimension Z = 2 :=
    (PrimeSpectrum.codimension_irreducibleClosedsOfPrime _).trans hr2
  -- hypothesis (4)
  have hcommon : ∀ Y : TopologicalSpace.IrreducibleCloseds D.X,
      (Y : Set D.X) ⊆ D.commonZeroSet → 2 ≤ codimension Y := by
    intro Y hY
    let Y' : TopologicalSpace.IrreducibleCloseds (PrimeSpectrum R) := Y
    rw [show codimension Y = codimension Y' from rfl,
      PrimeSpectrum.codimension_eq_height_vanishingIdeal]
    have hq : (PrimeSpectrum.vanishingIdeal (Y' : Set (PrimeSpectrum R))).IsPrime :=
      PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp Y'.isIrreducible
    have hgen := genericPoint_mem_irreducibleCloseds Y'
    have hGq : I ≤ PrimeSpectrum.vanishingIdeal (Y' : Set (PrimeSpectrum R)) := by
      rw [← hG, Ideal.span_le]
      intro g hg
      exact (hvec g (Or.inl hg) _).mp
        ((D.commonZeroSet_subset_divisorSet (vec g (Or.inl hg))) (hY hgen))
    obtain ⟨m, hm, hmq⟩ := hq.inf_le'.mp hGq
    rw [← (hs m hm).eq_of_le hq.ne_top hmq]
    exact hmax m (hs m hm)
  let hyp : D.Hypotheses :=
    { locallyOfFiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
        (RingHom.finiteType_algebraMap.mpr inferInstance)
      quasiCompact := inferInstance
      geometricallyIrreducible := geom
      v₁ := vec e heS
      v₂ := vec (a * e) haeS
      v₃ := vec (b * e) hbeS
      Z := Z
      Z_component := hZcomp
      Z_not_subset := hZnot
      Z_codimension := hZcodim
      commonZeroSet_codimension := hcommon }
  refine ⟨V, inferInstance, ⟨hyp⟩, fun w m hm ↦ ?_⟩
  have vanishes : (toSections R).symm (w : AffineFamily.sections k R) ∈ I := toSections_symm_mem hSI w.property
  exact (Finset.inf_le (f:=id) hm : I ≤ m) vanishes

end DimensionGrowth
