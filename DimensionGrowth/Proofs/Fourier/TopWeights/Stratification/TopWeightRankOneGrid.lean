/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightStratification
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneParameterFieldPresentation

/-! For a one-dimensional top-weight piece there is no cancellation
between pure eigenvalues. Its fourth moment bounds the original
finite-field parameter count directly in every large extension. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth

/-- A chosen geometric parameter is rational over intermediate fields
of arbitrarily large finite cardinality, with the same embedding in the
original algebraic closure. -/
theorem topWeightExtension_throughParameter {k : Type} [Field k] [Fintype k] {p : ℕ}
    (z : Vec (Alg k) p) (t : ℕ) :
    ∃ (E : TopWeightExtension k) (x : Vec E.carrier p),
      extendVec E.embedding.toRingHom x=z ∧ t≤Fintype.card E.carrier := by
  let marks (i : Fin t) : Alg k := Infinite.natEmbedding (Alg k) i.val
  let w := Fin.append z marks
  let D := Deligne.parameterResidueField w
  let y := Deligne.residueParameter w
  let E : TopWeightExtension k := { carrier := D, embedding := D.val }
  refine ⟨E,front (n:=t) y,?_,?_⟩
  · funext i
    exact Fin.append_left z marks i
  · have inj : Function.Injective (back (m:=p) y) := by
      intro u v eq
      apply Fin.ext
      apply (Infinite.natEmbedding (Alg k)).injective
      simpa only [back,y,Deligne.residueParameter,w,Fin.append_right,marks] using congrArg Subtype.val eq
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

variable {k : Type} [Field k] [Fintype k] {p n : ℕ} (H : EtaleData) (trace : Claim.traceAndWeights H)
  (A : Phase k p n) (ψ : AddChar k ℂ) (odd : ringChar k≠2) (defined : A.definedOver)
  (bounded : ∃ b,A.bounded b) (nt : ψ≠1)

include trace odd defined bounded nt

/-- The absolute trace of a single weight-i eigenvalue is fixed over every
extension representing this geometric parameter. -/
theorem topWeightTrace_norm_of_rankOne (E : TopWeightExtension k) (x : Vec E.carrier p) (i : ℕ)
    (one : H.weightRank A ψ (extendVec E.embedding.toRingHom x) i i=1) :
    ‖E.top H A ψ i x‖ = residueSize E.carrier^((i:ℝ)/2) := by
  classical
  let L := (H.eigenvalues A ψ E.embedding x i).filter (fun a ↦ ‖a‖=residueSize E.carrier^((i:ℝ)/2))
  have spec := ((trace k p n A ψ odd defined bounded nt E.carrier E.embedding x).1 i).2.2.1 (i:ℤ)
  have card : L.card=1 := by simpa [L] using spec.symm.trans one
  obtain ⟨v,eq⟩ := Multiset.card_eq_one.mp card
  have hv : v∈L := eq ▸ Multiset.mem_singleton_self _
  have weight := (Multiset.mem_filter.mp hv).2
  change ‖(-1:ℂ)^i*L.sum‖=_
  simp [eq,weight]

/-- At every rank-one point, sufficiently large extensions give a pointwise
fourth-moment lower bound without an endomorphism-sheaf trace formula. -/
theorem topWeight_rankOne_normLower (E : TopWeightExtension k) (x : Vec E.carrier p) (i : ℕ)
    (one : H.weightRank A ψ (extendVec E.embedding.toRingHom x) i i=1)
    (cut : ∀ j>i,H.rank A ψ (extendVec E.embedding.toRingHom x) j=0)
    (large : 2*((∑ j ∈ Finset.range (2*n+1),H.rank A ψ (extendVec E.embedding.toRingHom x) j : ℕ):ℝ)
      ≤ Real.sqrt (residueSize E.carrier)) :
    residueSize E.carrier^((i:ℝ)/2)/2 ≤ ‖extensionSum A E.embedding ψ x‖ := by
  let Q := residueSize E.carrier
  have q : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have err := extensionSum_topWeight_error H trace A ψ odd defined bounded nt E.embedding x i cut
  have norm := topWeightTrace_norm_of_rankOne H trace A ψ odd defined bounded nt E x i one
  have factor : Q^((i:ℝ)/2)=Real.sqrt Q*Q^(((i:ℝ)-1)/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add q]; congr 1; ring
  have bound := mul_le_mul_of_nonneg_right large (Real.rpow_nonneg q.le (((i:ℝ)-1)/2))
  have tri := norm_le_norm_sub_add (E.top H A ψ i x) (extensionSum A E.embedding ψ x)
  change ‖E.top H A ψ i x-extensionSum A E.embedding ψ x‖≤_*Q^_ at err
  change Q^_/2≤_
  rw [norm,factor] at tri
  linarith

/-- Every point of a rank-one top-weight locus costs at least
one sixteenth of Q^(2i) in the original fourth moment. -/
theorem topWeight_rankOne_gridFourth (E : TopWeightExtension k) (T : Finset (Vec E.carrier p)) (i : ℕ)
    (one : ∀ x∈T,H.weightRank A ψ (extendVec E.embedding.toRingHom x) i i=1)
    (cut : ∀ x∈T,∀ j>i,H.rank A ψ (extendVec E.embedding.toRingHom x) j=0)
    (large : ∀ x∈T,2*((∑ j ∈ Finset.range (2*n+1),H.rank A ψ (extendVec E.embedding.toRingHom x) j : ℕ):ℝ)
      ≤ Real.sqrt (residueSize E.carrier)) :
    (T.card:ℝ)*residueSize E.carrier^(2*i) ≤ 16*∑ x∈T,‖extensionSum A E.embedding ψ x‖^4 := by
  let Q := residueSize E.carrier
  have q : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have power : (Q^((i:ℝ)/2))^4=Q^(2*i) := calc
    _ = Q^(((i:ℝ)/2)*4) := (Real.rpow_mul_natCast q.le _ 4).symm
    _ = Q^((2*i:ℕ):ℝ) := by push_cast; congr 1; ring
    _ = _ := Real.rpow_natCast _ _
  rw [Finset.mul_sum]
  calc
    _ = ∑ _x∈T,Q^(2*i) := by simp [Q]
    _ ≤ _ := Finset.sum_le_sum fun x hx ↦ by
      have lower := topWeight_rankOne_normLower H trace A ψ odd defined bounded nt E x i
        (one x hx) (cut x hx) (large x hx)
      have h := pow_le_pow_left₀ (by positivity) lower 4
      change (Q^((i:ℝ)/2)/2)^4 ≤ _ at h
      rw [div_pow,power] at h
      linarith

/-- With the moment bound of `Claim.detectTopWeight` on all extensions and no higher degrees,
a weight-i fibre of rank exactly one forces a fourth-moment exponent at least
2i. This works at each original geometric parameter, irrespective of its field
of definition and without a global complexity bound for the pure locus. -/
theorem topWeight_rankOne_forces_exponent (i : ℕ) (a : ℤ) (V : Set (Vec (Alg k) p))
    {z : Vec (Alg k) p} (mem : z∈V) (one : H.weightRank A ψ z i i=1) (cut : ∀ j>i,H.rank A ψ z j=0)
    (moment : ∃ C : ℝ, ∀ (E : TopWeightExtension k),
      ∑ x : Vec E.carrier p,V.indicator (fun _ ↦ ‖extensionSum A E.embedding ψ x‖^4) (extendVec E.embedding.toRingHom x)
        ≤ C*residueSize E.carrier^a) : (2:ℤ)*i≤a := by
  classical
  obtain ⟨C,fourth⟩ := moment
  choose F x above card using topWeightExtension_throughParameter z
  let Q (j : ℕ) := residueSize (F j).carrier
  let top (j : ℕ) (_ : Unit) := (F j).top H A ψ i (x j)
  let phase (j : ℕ) (_ : Unit) := extensionSum A (F j).embedding ψ (x j)
  let R : ℝ := (∑ t∈Finset.range (2*n+1),H.rank A ψ z t : ℕ)
  have hQ (j) : 0<Q j := Nat.cast_pos.mpr Fintype.card_pos
  have size := topWeight_stratum_dimension (α:=fun _ ↦ Unit) (fun _ ↦ Finset.univ) top phase Q 0 i a
    1 1 R C (by norm_num) (by norm_num)
  have result : (0:ℤ)≤a-2*i := by
    apply size
    · intro j; change 1 ≤ (Fintype.card (F j).carrier : ℝ); exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α:=(F j).carrier))
    · intro r
      obtain ⟨j,hj⟩ := exists_nat_ge r
      exact ⟨j,hj.trans (by change (j:ℝ) ≤ (Fintype.card (F j).carrier : ℝ); exact_mod_cast card j)⟩
    · intro j; simp
    · intro j
      have eq := topWeightTrace_norm_of_rankOne H trace A ψ odd defined bounded nt (F j) (x j) i (by rwa [above])
      change ‖top j ()‖ = (Q j)^((i:ℝ)/2) at eq
      simp only [one_mul,zero_add]
      rw [show (∑ y : Unit, ‖top j y‖^2) = ‖top j ()‖^2 by simp,eq,←Real.rpow_mul_natCast (hQ j).le _ 2]
      rw [show (i:ℝ)/2*(2:ℕ)=(i:ℝ) by push_cast; ring,Real.rpow_natCast]
    · intro j u _
      have err := extensionSum_topWeight_error H trace A ψ odd defined bounded nt (F j).embedding (x j) i (by rwa [above])
      rw [above] at err
      exact err
    · intro j
      let term (y : Vec (F j).carrier p) := V.indicator (fun _ ↦ ‖extensionSum A (F j).embedding ψ y‖^4)
        (extendVec (F j).embedding.toRingHom y)
      have nonneg (y) : 0≤term y := by
        change 0 ≤ V.indicator _ _
        by_cases h : extendVec (F j).embedding.toRingHom y∈V
        · rw [Set.indicator_of_mem h]; positivity
        · rw [Set.indicator_of_notMem h]
      have h := (Finset.single_le_sum (f:=term) (fun y _ ↦ nonneg y) (Finset.mem_univ (x j))).trans (fourth (F j))
      have on : extendVec (F j).embedding.toRingHom (x j)∈V := (above j) ▸ mem
      change V.indicator _ _ ≤ _ at h
      rw [Set.indicator_of_mem on] at h
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_unit,one_smul,phase,Q] using h
  omega

/-- The full negative-dimension conclusion of `Claim.detectTopWeight` for a rank-at-most-one
top-weight piece, with the original quantifiers over finite extensions. -/
theorem topWeight_empty_below_twiceDegree (i : ℕ) (a : ℤ) (low : a<2*(i:ℤ))
    (V : Set (Vec (Alg k) p)) {b : ℕ} (complex : complexity V b)
    (thin : ∀ z∈V,H.weightRank A ψ z i i≤1) (cut : ∀ z∈V,∀ j>i,H.rank A ψ z j=0)
    (moment : ∃ C : ℝ, ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
      (ι : E →ₐ[k] Alg k), ∑ x : Vec E p,V.indicator (fun _ ↦ ‖extensionSum A ι ψ x‖^4) (extendVec ι.toRingHom x)
        ≤ C*residueSize E^a) :
    let S := {z | z∈V ∧ H.weightRank A ψ z i i≠0}
    S=∅ ∧ dimAtMost S (a-2*i) ∧ complexity S b := by
  obtain ⟨C,mom⟩ := moment
  have empty : {z | z∈V ∧ H.weightRank A ψ z i i≠0}=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨on,nz⟩
    have one : H.weightRank A ψ z i i=1 := by have := thin z on; omega
    exact low.not_ge (topWeight_rankOne_forces_exponent H trace A ψ odd defined bounded nt i a V on
      one (cut z on) ⟨C,fun E ↦ mom E.carrier E.embedding⟩)
  refine ⟨empty,Or.inl empty,?_⟩
  rw [empty]
  exact ⟨complex.1,[],by simp,by simp,by simp⟩

end DimensionGrowth
