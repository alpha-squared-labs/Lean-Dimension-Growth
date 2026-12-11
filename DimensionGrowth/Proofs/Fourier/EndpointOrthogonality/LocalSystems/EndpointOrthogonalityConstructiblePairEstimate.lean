/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityDisplacedTraceBound
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointLocallyClosedCover
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointLocallyClosed
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOriginalScalars

/-! The two masks in a shifted correlation are cut together on the original
physical space. Inclusion-exclusion keeps the shifted cubic fixed on every
intersection, including when the frame is nonsplit. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

private theorem indicatorSum_cover_bound {α : Type*} [Fintype α] {r : ℕ}
    (U : Fin r → Set α) (w : α → ℂ) {M : ℝ} (pos : 0 ≤ M)
    (bound : ∀ t : Finset (Fin r), t.Nonempty → ‖∑ x, (⋂ i ∈ t, U i).indicator w x‖ ≤ M) :
    ‖∑ x, (⋃ i, U i).indicator w x‖ ≤ (2:ℝ)^r * M := by
  classical
  let s := (Finset.univ : Finset (Fin r)).powerset.filter Finset.Nonempty
  have eq (x) : (⋃ i, U i).indicator w x =
      ∑ t ∈ s, ((-1:ℤ)^(t.card+1)) • (⋂ i ∈ t, U i).indicator w x := by
    simpa [s] using Finset.indicator_biUnion_eq_sum_powerset Finset.univ U w x
  simp_rw [eq]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum]
  calc
    _ ≤ ∑ t ∈ s, ‖((-1:ℤ)^(t.card+1)) • ∑ x, (⋂ i ∈ t, U i).indicator w x‖ := norm_sum_le ..
    _ ≤ ∑ _t ∈ s, M := by
      apply Finset.sum_le_sum
      intro t ht
      simpa [zsmul_eq_mul,norm_mul] using bound t (Finset.mem_filter.mp ht).2
    _ = (s.card:ℝ)*M := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ pos
      exact_mod_cast (show s.card ≤ 2^r by
        simpa [s] using Finset.card_filter_le (s := (Finset.univ : Finset (Fin r)).powerset) Finset.Nonempty)

private theorem locallyClosedMask_inter {K : Type} [Field K] {n : ℕ}
    {S T : Set (Vec K n)} (s : EndpointOrthogonality.LocallyClosedMask S) (t : EndpointOrthogonality.LocallyClosedMask T) :
    EndpointOrthogonality.LocallyClosedMask (S ∩ T) := by
  obtain ⟨A,D,a,d,rfl⟩ := s
  obtain ⟨C,F,c,f,rfl⟩ := t
  refine ⟨_,_,EndpointOrthogonality.algebraicInter a c,EndpointOrthogonality.algebraicUnion d f,?_⟩
  ext x
  simp only [Set.mem_inter_iff,Set.mem_sdiff,Set.mem_union]
  tauto

private theorem bounded_mask_intersections (n b r : ℕ) :
    ∃ B, ∀ (K : Type) [Field K] (U : Fin r → Set (Vec K n)),
      (∀ i, EndpointOrthogonality.LocallyClosedMask (U i) ∧ complexity (U i) b) →
      ∀ t : Finset (Fin r), EndpointOrthogonality.LocallyClosedMask (⋂ i ∈ t, U i) ∧ complexity (⋂ i ∈ t, U i) B := by
  classical
  refine ⟨(Finset.range (r+1)).sup (interBudget n b),?_⟩
  intro K _ U pieces t
  have h (s : Finset (Fin r)) : EndpointOrthogonality.LocallyClosedMask (⋂ i ∈ s, U i) ∧
      complexity (⋂ i ∈ s, U i) (interBudget n b s.card) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,Set.iInter_of_empty,Set.iInter_univ,Finset.card_empty]
      constructor
      · apply EndpointOrthogonality.locallyClosedMask_of_open
        simpa using EndpointOrthogonality.algebraicOne (1 : Poly K n)
      · simpa using complexity_iInter (fun i : Fin 0 ↦ U (Fin.elim0 i)) (fun i ↦ Fin.elim0 i)
    | insert i s hi ih =>
      rw [Finset.set_biInter_insert,Finset.card_insert_of_notMem hi]
      exact ⟨locallyClosedMask_inter (pieces i).1 ih.1,(pieces i).2.inter ih.2⟩
  exact ⟨(h t).1,(h t).2.enlarge (Finset.le_sup (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (by simpa using t.card_le_univ))))⟩

end DimensionGrowth

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EllipticArtinSchreier
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)

private def effectiveMask (h : Vec k n) (pair : Bool) : Set (Vec (Alg k) n) :=
  {x | x ∈ E.openSet ∧ (pair = true → x + extendVec (algebraMap k (Alg k)) h ∈ E.openSet)}

private theorem effectiveMask_zero (pair : Bool) : E.effectiveMask 0 pair = E.openSet := by
  ext x
  have zero : extendVec (algebraMap k (Alg k)) (0 : Vec k n) = 0 := by ext; simp [extendVec]
  cases pair <;> simp [effectiveMask,zero]

private theorem effectiveMask_size {b : ℕ} (h : Vec k n) (pair : Bool) (size : complexity E.openSet b) :
    complexity (E.effectiveMask h pair) (b + ((n+n)+b) + b*((n+n)+b)) := by
  cases pair
  · simpa [effectiveMask] using size.enlarge (show b≤b+((n+n)+b)+b*((n+n)+b) by omega)
  · simpa [effectiveMask,Set.inter_def] using size.inter (E.translatedOpen_complexity size h)

private theorem effectiveMask_stable (h : Vec k n) (pair : Bool) (σ : Alg k ≃ₐ[k] Alg k) (x) :
    extendVec σ.toRingHom x ∈ E.effectiveMask h pair ↔ x ∈ E.effectiveMask h pair := by
  have eq : extendVec σ.toRingHom (x+extendVec (algebraMap k (Alg k)) h) =
        extendVec σ.toRingHom x+extendVec (algebraMap k (Alg k)) h := by
      funext i
      exact (map_add σ _ _).trans (congrArg (_ + ·) (σ.commutes (h i)))
  simp only [effectiveMask,Set.mem_ofPred_eq,←eq,E.descent]

private theorem effectiveMask_period (h : Vec k n) (pair : Bool) (w) (hw : w ∈ endpointGaloisHull E) (x) :
    x+w ∈ E.effectiveMask h pair ↔ x ∈ E.effectiveMask h pair := by
  simp only [effectiveMask,Set.mem_ofPred_eq,add_right_comm x w,endpointGaloisHull_mask E w hw]

private theorem effectiveMask_cover (n b : ℕ) : ∃ (D N : ℕ), ∀ (k : Type) [Field k] (f t : ℕ)
    (E : Endpoint k n f t) (h : Vec k n) (pair : Bool), complexity E.openSet b →
    ∃ (r : ℕ) (U : Fin r → Set (Vec (Alg k) n)), r ≤ N ∧
      (∀ i, U i ⊆ E.effectiveMask h pair ∧ LocallyClosedMask (U i) ∧ complexity (U i) D ∧
        (∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ U i ↔ x ∈ U i) ∧
        ∀ w ∈ endpointGaloisHull E, ∀ x, x+w ∈ U i ↔ x ∈ U i) ∧
      ∀ x : Vec k n, geomGrid (E.effectiveMask h pair) x ↔ ∃ i, geomGrid (U i) x := by
  let c := (n+n)+b
  let N := b+c+b*c
  obtain ⟨D,cover⟩ := stableLocallyClosedCover_withPeriods n N
  refine ⟨D,N,?_⟩
  intro k _ f t E h pair size
  apply cover k _ (endpointGaloisHull E)
  · exact E.effectiveMask_size h pair size
  · exact E.effectiveMask_stable h pair
  · intro σ w hw
    have mem := Set.mem_image_of_mem (extendVec σ.toRingHom) hw
    rwa [endpointGaloisHull_stable E σ] at mem
  · exact E.effectiveMask_period h pair

private def physicalPullback (S : Set (Vec (Alg k) n)) : Set (Vec k (2+n)) :=
  {y | back (extendVec (algebraMap k (Alg k)) y) ∈ S}

private def scalarSummand [Fintype k] (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool)
    (y : Vec k (2+n)) : ℂ := by
  classical
  let z := extendVec (algebraMap k (Alg k)) y
  exact if scalars pair (front z 0) (front z 1) then
    (Fintype.card k : ℂ)^(if pair then (-2:ℤ) else -1) * ψ (eval y (E.originalScalarPolynomial h l)) else 0

private theorem displacedSum_eq_indicator [Fintype k] (ψ : AddChar k ℂ) (s h l : Vec k n) (pair : Bool) :
    E.displacedSum ψ s h l pair =
      ∑ y, (physicalPullback (E.effectiveMask s pair)).indicator (E.scalarSummand ψ h l pair) y := by
  classical
  rw [displacedSum,displacedScalarPhase,polynomialPhase_ground_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  let z := extendVec (algebraMap k (Alg k)) y
  have eq : geomGrid (E.originalScalarDomain s pair) y ↔
      scalars pair (front z 0) (front z 1) ∧ y ∈ physicalPullback (E.effectiveMask s pair) := Iff.rfl
  rw [eq]
  by_cases inside : y ∈ physicalPullback (E.effectiveMask s pair) <;>
    by_cases sc : scalars pair (front z 0) (front z 1) <;>
    simp [inside,sc,scalarSummand,Set.indicator,z] at *

/-- On a nonempty intersection the zero mask displacement reads just that
piece, while its polynomial still has displacement h. Every such incidence
belongs to the original shifted incidence at the same scalars and frequency. -/
private theorem displacedSum_on_cover (n b : ℕ) : ∃ cap N, ∀ (k : Type) [Field k] [Fintype k]
    (f t : ℕ) (E : Endpoint k n f t), complexity E.openSet b →
    ∀ (ψ : AddChar k ℂ) (s h l : Vec k n) (pair : Bool) (M : ℝ), 0 ≤ M →
      (∀ T : Endpoint k n f t, T.displacedIncidence 0 h l pair ⊆ E.displacedIncidence s h l pair →
        complexity T.openSet cap → LocallyClosedMask T.openSet → ‖T.displacedSum ψ 0 h l pair‖ ≤ M) →
      ‖E.displacedSum ψ s h l pair‖ ≤ (2:ℝ)^N * M := by
  classical
  obtain ⟨B,N,cover⟩ := effectiveMask_cover n b
  choose D intersection using bounded_mask_intersections n B
  refine ⟨(Finset.range (N+1)).sup D,N,?_⟩
  intro k _ _ f t E size ψ s₀ h l pair M pos test
  obtain ⟨r,U,len,parts,ground⟩ := cover k f t E s₀ pair size
  let V (s : Finset (Fin r)) := ⋂ i ∈ s, U i
  let A (i : Fin r) := physicalPullback (U i)
  have union_ground : physicalPullback (E.effectiveMask s₀ pair) = ⋃ i, A i := by
    ext y
    simp only [Set.mem_iUnion]
    exact ground (back (m := 2) (n := n) y)
  rw [displacedSum_eq_indicator,union_ground]
  apply (indicatorSum_cover_bound A (E.scalarSummand ψ h l pair) pos ?_).trans
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) len) pos
  intro s hs
  obtain ⟨i,hi⟩ := hs
  have sub : V s ⊆ E.effectiveMask s₀ pair := fun x hx ↦ (parts i).1 ((Set.mem_iInter₂.mp hx) i hi)
  have descend (σ : Alg k ≃ₐ[k] Alg k) (x) : extendVec σ.toRingHom x ∈ V s ↔ x ∈ V s := by
    simp only [V,Set.mem_iInter]
    exact forall_congr' fun j ↦ forall_congr' fun _ ↦ (parts j).2.2.2.1 σ x
  have period (v) (hv : v ∈ endpointGaloisHull E) (x) : x+v ∈ V s ↔ x ∈ V s := by
    simp only [V,Set.mem_iInter]
    exact forall_congr' fun j ↦ forall_congr' fun _ ↦ (parts j).2.2.2.2 v hv x
  let T := E.withPeriodicMask (V s) descend period
  have inc : T.displacedIncidence 0 h l pair ⊆ E.displacedIncidence s₀ h l pair := by
    intro z hz
    exact ⟨⟨hz.1.1,sub hz.1.2.1⟩,hz.2⟩
  obtain ⟨lc,cx⟩ := intersection r (Alg k) U (fun j ↦ ⟨(parts j).2.1,(parts j).2.2.1⟩) s
  have bound := test T inc (cx.enlarge (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le len)))) lc
  have ground_inter : physicalPullback T.openSet = ⋂ j ∈ s, A j := by
    ext z
    simp [physicalPullback,A,T,withPeriodicMask,V]
  rw [displacedSum_eq_indicator,effectiveMask_zero,ground_inter] at bound
  exact bound

/-- With either scalar convention, empty reduced incidence forces the
original sum to vanish in every odd characteristic on a constructible mask. -/
theorem displacedSum_zero_of_empty_constructible [Fintype k] (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι)) (odd : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (s h l : Vec k n) (pair : Bool) (size : ∃ b, complexity E.openSet b)
    (empty : ¬ (E.displacedIncidence s h l pair).Nonempty) : E.displacedSum ψ s h l pair = 0 := by
  obtain ⟨b,hb⟩ := size
  obtain ⟨cap,N,transfer⟩ := displacedSum_on_cover n b
  apply norm_le_zero_iff.mp
  simpa using transfer k f t E hb ψ s h l pair 0 le_rfl (fun T inc cx lc ↦ by
    rw [T.displacedSum_zero_of_empty 0 h l pair ⟨cap,cx⟩ curves odd ι ψ nt
      (T.scalarSection_locallyClosed 0 pair lc) base trace (fun nonempty ↦ empty (nonempty.mono inc))]
    simp)

/-- With either scalar convention, empty reduced incidence forces the
original sum to vanish in every odd characteristic on a constructible mask. -/
theorem original_zero_of_empty_constructible_incidence [Fintype k] (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι)) (odd : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (h l : Vec k n) (pair : Bool) (size : ∃ b, complexity E.openSet b)
    (empty : ¬ ((E.reduced h l pair).domain 0).Nonempty) : E.original ψ h l pair = 0 := by
  rw [←E.displacedSum_self]
  exact E.displacedSum_zero_of_empty_constructible base ι curves trace odd ψ nt h h l pair size
    (E.displacedIncidence_self h l pair ▸ empty)

/-- For every bounded constructible mask and every displacement, a dimension
bound on the actual reduced incidence gives the normalized `Claim.nonsplitOrthogonality` estimate on
the ground field. Both characteristics and constants are uniform in the data. -/
theorem constructibleEndpoint_dimension_bound (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) (n b : ℕ) :
    ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (k : Type) [Field k] [Fintype k], p < ringChar k →
      ∀ (f t : ℕ) (E : Endpoint k n f t), complexity E.openSet b →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ (h l : Vec k n) (pair : Bool) (d : ℕ),
        dimAtMost ((E.reduced h l pair).domain 0) d →
        ‖E.original ψ h l pair‖ ≤ C * residueSize k^((f:ℝ)-(if pair then 2 else 1)+d) := by
  obtain ⟨cap,N,transfer⟩ := displacedSum_on_cover n b
  obtain ⟨p,C,pos,estimate⟩ := displacedSum_dimension_bound base ι curves trace betti n cap
  refine ⟨p,(2:ℝ)^N*C,by positivity,?_⟩
  intro k _ _ good f t E size ψ nt h l pair d dim
  rw [mul_assoc]
  rw [←E.displacedSum_self]
  apply transfer k f t E size ψ h h l pair _ (mul_nonneg pos (Real.rpow_nonneg (by unfold residueSize; positivity) _))
  exact fun T inc cx lc ↦ estimate k good f t T 0 h l pair ψ nt cx (T.scalarSection_locallyClosed 0 pair lc)
    d (dimAtMost_subset inc (E.displacedIncidence_self h l pair ▸ dim))

end DimensionGrowth.Endpoint
