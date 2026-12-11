/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientSecantChoices
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.AmbientMinimalDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.ScalarInvariantTopComponents

/-! The basic degree bound for a nondegenerate integral projective variety
in characteristic zero. A linear section may have excess components away
from the marked points. Only the components through a mark need be points. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {n d c r δ : ℕ}

/-- Transverse isolated projective marks in an arbitrary linear section
consume at least one unit of the original reduced degree budget each. -/
theorem projectiveDegreeCover.transverseMarks {P : Ideal (Poly k n)} (initial : projectiveDegreeCover P δ)
    (W : Submodule k (Vec k n)) (x : Fin r → Vec k n) (on : ∀ i, x i ∈ zeroLocus k P)
    (inW : ∀ i, x i ∈ W) (nz : ∀ i, x i ≠ 0) (distinct : ∀ i j, i ≠ j → x j ∉ k ∙ x i)
    (transverse : ∀ i, W ⊓ curveConeTangent P (x i) ≤ k ∙ x i) : r ≤ δ := by
  classical
  obtain ⟨forms,linear,locus⟩ := subspace_linearEquations W
  let H : Ideal (Poly k n) := Ideal.span {f | f ∈ forms}
  obtain ⟨pieces,budget,props,cover⟩ := initial.linearSections forms linear
  let Q (t : Fin pieces.length) := (pieces.get t).1
  have getMark (i : Fin r) : ∃ t : Fin pieces.length, x i ∈ zeroLocus k (Q t) := by
    have cut : x i ∈ zeroLocus k H := locus.ge (inW i)
    have both : x i ∈ zeroLocus k (P ⊔ H) := by
      intro f hf
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hf
      rw [map_add,on i a ha,cut b hb,zero_add]
    obtain ⟨t,ht,inside⟩ := (cover (x i) (nz i)).mp both
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨j,inside⟩
  choose piece inside using getMark
  let dir (i : Fin r) := Projectivization.mk k (x i) (nz i)
  have projective (i : Fin r) : dir i ∈ idealPoints (Q (piece i)) := by
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k (x i) (nz i)
    change (a:k) • x i = (dir i).rep at rep
    change (dir i).rep ∈ zeroLocus k _
    rw [←rep]
    exact homogeneous_zeroLocus_smul _ (props _ (pieces.get_mem (piece i))).2.1.1 (inside i) (a:k)
  have single (i : Fin r) : (idealPoints (Q (piece i))).Subsingleton := by
    let t := pieces.get (piece i)
    obtain ⟨le,hQ,_,degree⟩ := props t (pieces.get_mem (piece i))
    have radical := (vanishingIdeal_zeroLocus_eq_radical (K:=k) t.1).trans hQ.2.1.radical
    have dim : affineDim (zeroLocus k t.1) = ↑(t.2.1+1) := by
      rw [affineDim,radical,coneDimension_of_dimDegree _ hQ degree]
    have primeQ : (vanishingIdeal k (zeroLocus k t.1)).IsPrime := by rw [radical]; exact hQ.2.1
    have lower := primeSet_tangent_lower primeQ dim (inside i)
    rw [radical] at lower
    have left : P ≤ t.1 := (show P ≤ P ⊔ H from le_sup_left).trans le
    have right : H ≤ t.1 := (show H ≤ P ⊔ H from le_sup_right).trans le
    have sub : curveConeTangent t.1 (x i) ≤ W ⊓ curveConeTangent P (x i) := by
      intro v hv
      have van := (mem_curveConeTangent ..).mp hv
      constructor
      · rw [←locus,zeroLocus_span]
        intro L hL
        change eval v L = 0
        have eq := van L (right (Ideal.subset_span hL))
        simpa only [polar_homogeneous_one (linear L hL),eval_C] using eq
      · exact (mem_curveConeTangent ..).mpr (fun f hf ↦ van f (left hf))
    have cap := (lower.trans (Submodule.finrank_mono (sub.trans (transverse i)))).trans_eq
      (finrank_span_singleton (nz i))
    have zero : t.2.1 = 0 := by omega
    rw [zero] at degree
    have one : t.2.2 ≤ 1 := by
      by_contra! many
      have empty := zeroDimensional_noPoint t.1 hQ.2.1 degree many
      exact (Set.eq_empty_iff_forall_notMem.mp empty _ (projective i))
    obtain ⟨finite,count⟩ := zeroDimensional_pointCount t.1 degree
    exact fun _ ha _ hb ↦ (Set.ncard_le_one finite).mp (count.trans one) _ ha _ hb
  have inj : Function.Injective piece := by
    intro i j same
    by_contra diff
    have eq : dir i = dir j := single i (projective i) (same ▸ projective j)
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' k ..).mp eq
    exact distinct j i (Ne.symm diff) (Submodule.mem_span_singleton.mpr ⟨a,ha⟩)
  have length (l : List (Ideal (Poly k n) × ℕ × ℕ)) (pos : ∀ t ∈ l, 0 < t.2.2) :
      l.length ≤ (l.map (fun t ↦ t.2.2)).sum := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have h := pos t List.mem_cons_self
      have tail := ih (fun u hu ↦ pos u (List.mem_cons_of_mem _ hu))
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  have marks : r ≤ pieces.length := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective piece inj
  exact marks.trans ((length pieces (fun t ht ↦ (props t ht).2.2.1)).trans budget)

/-- An integral nondegenerate X in projective space has degree at least
codim X + 1, for the Hilbert-polynomial degree of its given embedding. -/
theorem spanningProjective_degree_ge_codimension [CharZero k] (P : Ideal (Poly k n))
    (hp : IsProjectiveIdeal P) (degree : DimDegree P d δ)
    (span : Submodule.span k (zeroLocus k P) = ⊤) (codim : d+1+c=n) : c+1 ≤ δ := by
  cases n with
  | zero => omega
  | succ n =>
    have radical := (vanishingIdeal_zeroLocus_eq_radical (K:=k) P).trans hp.2.1.radical
    have dim : affineDim (zeroLocus k P) = ↑(d+1) := by
      rw [affineDim,radical,coneDimension_of_dimDegree P hp degree]
    have pos : 0 < δ := by
      obtain ⟨G,nG,_,lead,_⟩ := degree
      apply Nat.pos_of_ne_zero
      intro z
      have fac : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      exact (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr nG) fac)
        (by simpa only [z,Nat.cast_zero] using lead)
    have prime : (vanishingIdeal k (zeroLocus k P)).IsPrime := by rw [radical]; exact hp.2.1
    obtain ⟨x,on,nz,diff,cross⟩ := spanningCone_transverseMarks prime span
      (fun a _ hx ↦ homogeneous_zeroLocus_smul _ hp.1 hx a) dim codim
    rw [radical] at cross
    exact (prime_degreeCover P hp degree pos).transverseMarks _ x on
      (fun i ↦ Submodule.subset_span (Set.mem_range_self i)) nz diff cross

omit [IsAlgClosed k] in
/-- A spanning irreducible cone in a positive-dimensional vector space
defines a homogeneous projective prime. -/
theorem spanningCone_projectiveIdeal [Infinite k] {S : Set (Vec k n)} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S = ⊤)
    (positive : 0 < n) : IsProjectiveIdeal (vanishingIdeal k S) := by
  let i : Fin n := ⟨0,positive⟩
  have coord : X i ∉ vanishingIdeal k S := by
    intro h
    let l : Vec k n →ₗ[k] k := LinearMap.proj i
    have sub : Submodule.span k S ≤ l.ker := by
      apply Submodule.span_le.mpr
      intro z hz
      change z i = 0
      simpa only [aeval_X] using h z hz
    have impossible : l (Pi.single i 1) = 0 := sub (span ▸ Submodule.mem_top)
    simp [l] at impossible
  exact ⟨fun _ hf t ↦ scalarStable_homogeneousComponent (fun a _ ↦ closed.2 a) hf t,prime,i,coord⟩

/-- The degree of a prime affine cone spanning its ambient space is at least its codimension
plus one. -/
theorem spanningCone_degree_ge_codimension [CharZero k] {S : Set (Vec k n)} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S = ⊤)
    (degree : coneDegree S d δ) (codim : d+1+c=n) : c+1 ≤ δ := by
  have proj := spanningCone_projectiveIdeal closed prime span (by omega : 0 < n)
  exact spanningProjective_degree_ge_codimension _ proj degree (by rw [closed.1]; exact span) codim

/-- A cone of given positive affine dimension has an actual embedded
degree, with the nondegenerate lower bound for this same Hilbert polynomial. -/
theorem spanningCone_exists_degree_ge_codimension [CharZero k] {S : Set (Vec k n)} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S = ⊤)
    (dim : affineDim S = ↑(d+1)) (codim : d+1+c=n) : ∃ δ, coneDegree S d δ ∧ c+1 ≤ δ := by
  have proj := spanningCone_projectiveIdeal closed prime span (by omega : 0 < n)
  obtain ⟨e,δ,_,degree⟩ := projectiveIdeal_has_dimDegree _ proj
  have krull := coneDimension_of_dimDegree _ proj degree
  have same : e+1=d+1 := by exact_mod_cast krull.symm.trans dim
  rw [Nat.succ.inj same] at degree
  exact ⟨δ,degree,spanningCone_degree_ge_codimension closed prime span degree codim⟩

/-- On the original spanning singular component the
codimension-four lower bound and the excluded degree-five case give six. -/
theorem spanningSingular_degree_ge_six [CharZero k] (minimal : Claim.minimalDegree)
    {F : Poly k n} {S : Set (Vec k n)} (hom : F.IsHomogeneous 3) (full : effective F = n)
    (high : 8 ≤ n) (component : maxSingularComponent F S) (spans : Submodule.span k S = ⊤)
    (dim : affineDim S = ↑(n-4)) (noTranslations : ∀ v : Vec k n, (∀ x ∈ S, x+v ∈ S) → v = 0)
    (degree : coneDegree S (n-5) δ) : 6 ≤ δ := by
  have lower := spanningCone_degree_ge_codimension component.1 component.2.1 spans degree (c:=4) (by omega)
  have excluded := spanningSingular_degree_ne_five minimal hom full high component spans dim noTranslations
  by_contra! small
  have five : δ=5 := by omega
  exact excluded (five ▸ degree)

/-- The hypotheses for a spanning maximal singular component give a degree at least
six for the actual singular component without a separately supplied degree. -/
theorem spanningSingular_exists_degree_ge_six [CharZero k] (minimal : Claim.minimalDegree)
    {F : Poly k n} {S : Set (Vec k n)} (hom : F.IsHomogeneous 3) (full : effective F = n)
    (high : 8 ≤ n) (component : maxSingularComponent F S) (spans : Submodule.span k S = ⊤)
    (dim : affineDim S = ↑(n-4)) (noTranslations : ∀ v : Vec k n, (∀ x ∈ S, x+v ∈ S) → v = 0) :
    ∃ δ, coneDegree S (n-5) δ ∧ 6 ≤ δ := by
  have size : n-4=n-5+1 := by omega
  obtain ⟨δ,degree,_⟩ := spanningCone_exists_degree_ge_codimension component.1 component.2.1 spans
    (d:=n-5) (c:=4) (by simpa only [←size] using dim) (by omega)
  exact ⟨δ,degree,spanningSingular_degree_ge_six minimal hom full high component spans dim noTranslations degree⟩

end DimensionGrowth
