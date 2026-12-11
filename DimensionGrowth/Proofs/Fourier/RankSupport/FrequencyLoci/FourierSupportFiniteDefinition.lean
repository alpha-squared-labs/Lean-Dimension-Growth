/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistOrdinaryDualVanishing
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.KrullDimension.Field

/-! The geometric top-stalk comparison needed for `Claim.fourierSupport` is only used at
positive-dimensional fibres on which every top component has output span
strictly greater than its dimension. The base and frequency can be defined
over a single finite intermediate field, with the original character and
the same rank operation. -/

@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open EllipticArtinSchreier

/-- Both the base point and the actual frequency lie in a single finite
subextension of the specified algebraic closure. -/
theorem fourierParameters_finiteDefinition {k : Type} [Field k] [Fintype k] {p m : ℕ}
    (z : Vec (Alg k) p) (w : Vec (Alg k) m) :
    ∃ E : IntermediateField k (Alg k), FiniteDimensional k E ∧ Finite E ∧
      ∃ (u : Vec E p) (v : Vec E m), extendVec E.val.toRingHom u=z ∧ extendVec E.val.toRingHom v=w := by
  let A := Set.range z ∪ Set.range w
  let E := IntermediateField.adjoin k A
  let : Finite A := ((Set.finite_range z).union (Set.finite_range w)).to_subtype
  let : FiniteDimensional k E := inferInstanceAs (FiniteDimensional k (IntermediateField.adjoin k A))
  let u (i : Fin p) : E := ⟨z i,IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_range_self i))⟩
  let v (i : Fin m) : E := ⟨w i,IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_range_self i))⟩
  exact ⟨E,inferInstance,Module.finite_of_finite k,u,v,rfl,rfl⟩

theorem point_topComponent {k : Type} [Field k] {n : ℕ} {S : Set (Vec k n)} {x : Vec k n}
    (hx : x∈S) : topComponent S {x} 0 := by
  refine ⟨Set.Subset.antisymm ?_ (zeroLocus_vanishingIdeal_le _),inferInstance,?_,?_⟩
  · intro y hy
    apply Set.mem_singleton_iff.mpr
    funext j
    have eq := hy (X j-C (x j)) ((mem_vanishingIdeal_singleton_iff x _).mpr (by simp))
    simpa only [map_sub,aeval_X,aeval_C,Algebra.algebraMap_self,RingHom.id_apply,sub_eq_zero] using eq
  · change ringKrullDim (Poly k n ⧸ vanishingIdeal k {x})=↑(0:ℕ)
    let _ := Ideal.Quotient.field (vanishingIdeal k ({x} : Set (Vec k n)))
    exact ringKrullDim_eq_zero_of_field _
  · exact Set.singleton_subset_iff.mpr (zeroLocus_vanishingIdeal_le _ hx)

private theorem point_outputRank {k α : Type} [Field k] {m : ℕ} (D : α → Vec k m) (x : α) :
    finrank k (outputDirections D {x})=0 := by
  have zero : outputDirections D {x}=⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro u ⟨y,hy,v,hv,eq⟩
    rw [Set.mem_singleton_iff] at hy hv
    change u∈(⊥ : Submodule k (Vec k m))
    rw [eq,hy,hv,sub_self]; exact Submodule.zero_mem _
  rw [zero,finrank_bot]

/-- A zero-dimensional fibre has a point component with zero output span. -/
theorem positive_dim_of_strict_outputSpan {K : Type} [Field K] {n m e : ℕ}
    {S : Set (Vec K n)} {D : Vec K n → Vec K m} (dim : affineDim S = e)
    (wide : ∀ C, topComponent S C e → e < finrank K (outputDirections D C)) : 0 < e := by
  by_contra! he
  have zero : e = 0 := Nat.eq_zero_of_le_zero he
  have ne : S.Nonempty := by
    by_contra! empty
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at dim
    exact WithBot.bot_ne_coe dim
  obtain ⟨x,hx⟩ := ne
  have h := wide {x} (zero ▸ point_topComponent hx)
  rw [point_outputRank] at h
  omega

/-- Duality/excision comparison at finite-field-defined points. The sheaf
uses the original residue-field character, and the stalk is that of the
original geometric family. Only the span improvement over FOURIER's
ordinary codimension is relevant. -/
def FourierFiniteDefinitionDuality (H : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ),
    ringChar k≠2 → ψ≠1 → T.unit=1 → (∃ b,T.size b) → T.finiteFibres →
    ∀ (E : IntermediateField k (Alg k)) [FiniteDimensional k E] [Fintype E]
      (u : Vec E p) (v : Vec E m) (e : ℕ), 0<e →
      let z := extendVec E.val.toRingHom u
      let w := extendVec E.val.toRingHom v
      affineDim (T.domain z)=e →
      (∀ C,topComponent (T.domain z) C e → e<finrank (Alg k) (outputDirections (T.D z) C)) →
      (∀ C,topComponent (T.domain z) C e → ∀ ι : EllipticArtinSchreier.Coeff →+* ℂ,
        topTwistOrdinaryDualZero C (T.phasePolynomial z w) (twoAdicLift ι ψ)) →
      H.rank T.family ψ (Fin.append z w) (2*e)=0

/-- The perverse Fourier input gives support bounds in every degree and the refined top bound on
fibres with attained minimal output span. Duality over a finite field supplies Fourier rank
support on the remaining fibres. -/
theorem fourierSupport_of_finiteDefinitionDuality (H : EtaleData) (fourier : Claim.perverseFourierInput H)
    (dual : FourierFiniteDefinitionDuality H) : Claim.fourierSupport H := by
  intro b
  obtain ⟨d,rows⟩ := fourier_ordinarySupport H fourier b
  obtain ⟨p₀,kill⟩ := topTwist_uniformOrdinaryDualZero b
  refine ⟨d,max 2 p₀,?_⟩
  intro k _ _ good p n m T ψ nt size unit finite e i
  have odd : ringChar k≠2 := by omega
  obtain ⟨cx,ordinary⟩ := rows k p n m T ψ odd nt size finite e i
  refine ⟨cx,fun z dim ↦ ⟨ordinary z dim,?_⟩⟩
  intro topDegree a span
  subst i
  change (∀ C,topComponent (T.domain z) C e → a≤finrank (Alg k) (outputDirections (T.D z) C)) at span
  by_cases small : a≤e
  · rcases ordinary z dim with empty | ⟨size,rank⟩
    · exact Or.inl empty
    · exact Or.inr ⟨by omega,rank.trans (by exact_mod_cast (show m-(2*e-e)≤m-a by omega))⟩
  have big (C) (hC : topComponent (T.domain z) C e) : e<finrank (Alg k) (outputDirections (T.D z) C) :=
    lt_of_lt_of_le (Nat.lt_of_not_ge small) (span C hC)
  have pos := positive_dim_of_strict_outputSpan dim big
  apply fourier_topSupport_codim (T.domain z) dim
    (fun x ↦ eval (Fin.append z x) (geometric T.phase)) (T.D z) _ _ span
  intro w hw
  apply (T.levelExceptions_iff z w dim pos).mp
  by_contra out
  obtain ⟨E,df,fe,u,v,rfl,rfl⟩ := fourierParameters_finiteDefinition z w
  let : FiniteDimensional k E := df
  let : Fintype E := Fintype.ofFinite E
  have compact := dual k p n m T ψ odd nt (unit rfl) ⟨b,size⟩ finite E u v e pos
  apply hw (compact dim big ?_)
  intro C hC ι
  exact kill k ((le_max_right 2 p₀).trans_lt good) p n m T size _ _ e pos dim out C hC
    _ (twoAdicLift ι ψ) (twoAdicLift_ne_one ι nt)

end DimensionGrowth
