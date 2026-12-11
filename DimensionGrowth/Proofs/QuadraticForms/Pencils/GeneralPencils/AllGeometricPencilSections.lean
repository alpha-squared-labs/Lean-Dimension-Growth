/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTraceBounds
public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
public import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.LinearAlgebra.Projectivization.AffineChart
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! The two distinct cohomological interfaces used by `Claim.allGeometricSections`. The trace and
Betti estimates consume the degree cutoff for the affine, twisted phase.
Katz's specialization statement concerns the untwisted proper sections. -/

@[expose] public noncomputable section
open MvPolynomial Projectivization
namespace DimensionGrowth.PencilSections

variable {k : Type} [Field k] {M : ℕ}

/-- Dehomogenization in the chart where the last coordinate is one. -/
def dehomogenizeLast (P : Poly k (M+1)) : Poly k M := aeval (Fin.snoc X 1) P

private theorem eval_dehom (x : Vec k M) (P : Poly k (M+1)) :
    eval x (dehomogenizeLast P) = eval (Fin.snoc x 1) P := by
  let s : Fin (M+1) → Poly k M := Fin.snoc X 1
  change aeval (R := k) x (aeval s P) = _
  rw [comp_aeval_apply]
  have same : (fun i ↦ aeval x (s i)) = Fin.snoc x 1 := by
    funext i
    cases i using Fin.lastCases <;> simp [s]
  rw [same]
  rfl

private theorem degree_dehom (P : Poly k (M+1)) : (dehomogenizeLast P).totalDegree ≤ P.totalDegree := by
  simpa only [dehomogenizeLast,mul_one] using totalDegree_aeval_le (D := 1) P
    (f := Fin.snoc (X : Fin M → Poly k M) 1) (fun i _ ↦ by
    cases i using Fin.lastCases <;> simp)

/-- The original two affine equations and the nonhomogenized linear phase. -/
def affinePhase (q f : Poly k (M+1)) (v : Vec k M) : Phase k 0 M :=
  polynomialPhase {x | eval x (geometric (dehomogenizeLast q)) = 0 ∧ eval x (geometric (dehomogenizeLast f)) = 0} (linForm v)

private theorem eval_geometric_fixed (σ : Alg k ≃ₐ[k] Alg k) (x : Vec (Alg k) M) (P : Poly k M) :
    eval (extendVec σ.toRingHom x) (geometric P) = σ (eval x (geometric P)) := by
  have fixed : σ.toRingHom.comp (algebraMap k (Alg k)) = algebraMap k (Alg k) :=
    RingHom.ext fun a ↦ σ.commutes a
  have h := MvPolynomial.map_eval σ.toRingHom x (geometric P)
  rw [geometric,map_map,fixed] at h
  exact h.symm

theorem affinePhase_definedOver (q f : Poly k (M+1)) (v : Vec k M) :
    (affinePhase q f v).definedOver := by
  apply polynomialPhase_definedOver
  intro σ x
  change (_ = 0 ∧ _ = 0) ↔ _
  rw [eval_geometric_fixed σ x (dehomogenizeLast q),eval_geometric_fixed σ x (dehomogenizeLast f)]
  simp

theorem affinePhase_bounded (M : ℕ) : ∃ B, ∀ (k : Type) [Field k] (q f : Poly k (M+1))
    (v : Vec k M), q.IsHomogeneous 2 → f.IsHomogeneous 3 → (affinePhase q f v).bounded B := by
  obtain ⟨B,bound⟩ := geometricPolynomialPhase_bounded M (M+3+1) 1
  refine ⟨B,fun k _ q f v hq hf ↦ ?_⟩
  have gd (P : Poly k M) : (geometric P).totalDegree = P.totalDegree := by
    simp only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective]
  apply bound
  · let U : Chart (Alg k) M := ⟨[geometric (dehomogenizeLast q),geometric (dehomogenizeLast f)],[]⟩
    have hU : U.bounded 3 := by
      refine ⟨by simp [U],?_⟩
      intro P hp
      rcases (by simpa [U] using hp : P = geometric (dehomogenizeLast q) ∨ P = geometric (dehomogenizeLast f)) with rfl|rfl
      · rw [gd]
        exact (degree_dehom q).trans (hq.totalDegree_le.trans (by decide))
      · rw [gd]
        exact (degree_dehom f).trans hf.totalDegree_le
    have mask : U.carrier = {x | eval x (geometric (dehomogenizeLast q)) = 0 ∧
        eval x (geometric (dehomogenizeLast f)) = 0} := by
      ext x
      simp [U,Chart.carrier]
    exact mask ▸ Chart.complexity_carrier hU
  · apply IsHomogeneous.totalDegree_le ((IsHomogeneous.sum _ _ 1 ?_).map (algebraMap k (Alg k)))
    exact fun i _ ↦ isHomogeneous_C_mul_X (v i) i

theorem affinePhase_sum [Fintype k] (q f : Poly k (M+1)) (v : Vec k M) (ψ : AddChar k ℂ) :
    extensionSum (affinePhase q f v) (Algebra.ofId k (Alg k)) ψ 0 =
      phaseSum ψ {x | eval (Fin.snoc x 1) q = 0 ∧ eval (Fin.snoc x 1) f = 0} (dot v) := by
  classical
  let ι := Algebra.ofId k (Alg k)
  have inv (a : k) : geometricValue ι (ι a) = a := Function.leftInverse_invFun ι.injective a
  have val (x : Vec k M) (P : Poly k M) :
      eval (extendVec ι.toRingHom x) (geometric P) = ι (eval x P) := (MvPolynomial.map_eval ι.toRingHom x P).symm
  have unit : geometricValue ι 1 = 1 := by simpa only [map_one] using inv 1
  have expr (x : Vec k M) : eval x (linForm v) = dot v x := by simp [linForm,dot]
  change extensionSum (affinePhase q f v) ι ψ 0 = _
  unfold extensionSum phaseSum
  apply Finset.sum_congr rfl
  intro x _
  have mask : extendVec ι.toRingHom x ∈ (affinePhase q f v).domain (extendVec ι.toRingHom 0) ↔
      eval (Fin.snoc x 1) q = 0 ∧ eval (Fin.snoc x 1) f = 0 := by
    change (_ = 0 ∧ _ = 0) ↔ _
    rw [val x (dehomogenizeLast q),val x (dehomogenizeLast f)]
    simp [eval_dehom]
  simp only [mask,Set.mem_ofPred_eq]
  split_ifs
  · change (quadraticChar k (geometricValue ι 1) : ℂ) *
      extendChar (E := k) ψ (geometricValue ι (eval (extendVec ι.toRingHom x) (geometric (linForm v)))) = _
    rw [val x (linForm v),inv]
    simp [unit,expr,extendChar]
  · rfl

/-- The rational projective section of the pencil in homogeneous coordinates. -/
def properFibre (q f : Poly k (M+1)) (v : Vec k M) (t : k) : Set (Point k (M+1)) :=
  {P | eval P.rep q = 0 ∧ eval P.rep f = 0 ∧ dot v (front P.rep) = t * P.rep (Fin.last M)}

private def affineFibre (q f : Poly k (M+1)) (v : Vec k M) (t : k) : Set (Vec k M) :=
  {y | eval (Fin.snoc y 1) q = 0 ∧ eval (Fin.snoc y 1) f = 0 ∧ dot v y = t}

private theorem properFibre_on_chart (q f : Poly k (M+1)) (v : Vec k M) (t : k)
    (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3) (P : Point k (M+1))
    (openP : P ∈ affineOpen (Fin.last M)) :
    P ∈ properFibre q f v t ↔ affineChart (Fin.last M) P ∈ affineFibre q f v t := by
  let last := Fin.last M
  let s := (P.rep last)⁻¹
  have nz : P.rep last ≠ 0 := (mem_affineOpen_iff _ _).mp openP
  have ns : s ≠ 0 := inv_ne_zero nz
  have coords : s • P.rep = Fin.snoc (affineChart last P) 1 := by
    funext i
    simpa [s,last,div_eq_inv_mul,Fin.insertNth_last'] using
      rep_div_rep_eq_insertNth_affineChart i openP
  have head : front (Fin.snoc (affineChart last P) (1:k)) = affineChart last P := by
    funext i
    exact Fin.snoc_castSucc ..
  have lin : dot v (affineChart last P) = s * dot v (front P.rep) := by
    rw [←head,←coords]
    simp [dot,front,Finset.mul_sum,mul_left_comm]
  change (_ = 0 ∧ _ = 0 ∧ _ = _) ↔ (_ = 0 ∧ _ = 0 ∧ _ = _)
  rw [←coords,hq.eval_smul,hf.eval_smul,lin]
  simp only [mul_eq_zero,pow_ne_zero _ ns,false_or]
  change _ ↔ _ ∧ _ ∧ (P.rep last)⁻¹ * _ = t
  rw [inv_mul_eq_div,div_eq_iff nz]

private theorem fibre_card [Fintype k] (q f : Poly k (M+1)) (v : Vec k M) (t : k)
    (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3) :
    (properFibre q f v t).ncard =
      (affineFibre q f v t).ncard + (properFibre q f v 0 \ affineOpen (Fin.last M)).ncard := by
  classical
  let U := affineOpen (K:=k) (Fin.last M)
  let P := properFibre q f v t
  let I := properFibre q f v 0 \ U
  have part : P = P ∩ U ∪ I := by
    ext x
    by_cases hx : x ∈ U
    · simp [I,hx]
    · have zero : x.rep (Fin.last M) = 0 := not_ne_iff.mp fun h ↦ hx ((mem_affineOpen_iff _ _).mpr h)
      simp [P,I,hx,properFibre,zero]
  have disjoint : Disjoint (P ∩ U) I := Set.disjoint_left.mpr fun _ hx hy ↦ hy.2 hx.2
  have card : (P ∩ U).ncard = (affineFibre q f v t).ncard := by
    let e := affineChart (K:=k) (Fin.last M)
    have source : e.source = U := affineChart_source _
    have target : e.target = Set.univ := affineChart_target _
    apply Set.ncard_congr (fun x _ ↦ e x)
    · intro x hx
      exact (properFibre_on_chart q f v t hq hf x hx.2).1 hx.1
    · intro x y hx hy h
      exact e.injOn (source.symm ▸ hx.2) (source.symm ▸ hy.2) h
    · intro y hy
      have inTarget : y ∈ e.target := target.symm ▸ Set.mem_univ y
      have member : e.symm y ∈ U := source ▸ e.map_target inTarget
      have rev : e (e.symm y) = y := e.right_inv inTarget
      have inChart : e (e.symm y) ∈ affineFibre q f v t := by rwa [rev]
      exact ⟨e.symm y,⟨(properFibre_on_chart q f v t hq hf _ member).2 inChart,member⟩,rev⟩
  change P.ncard = _ + I.ncard
  conv_lhs => rw [part,Set.ncard_union_eq disjoint,card]

/-- The fixed base at infinity contributes zero to the sum of the rational
projective fibre counts against a nontrivial character. -/
theorem phaseSum_eq_properFibre_sum [Fintype k] (q f : Poly k (M+1)) (v : Vec k M)
    (ψ : AddChar k ℂ) (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3) (nt : ψ ≠ 1) :
    phaseSum ψ {y | eval (Fin.snoc y 1) q = 0 ∧ eval (Fin.snoc y 1) f = 0} (dot v) =
      ∑ t : k, ψ t * ((properFibre q f v t).ncard : ℂ) := by
  classical
  simp_rw [fibre_card q f v _ hq hf,Nat.cast_add,mul_add]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,AddChar.sum_eq_zero_of_ne_one nt,zero_mul,add_zero]
  have count (t : k) : ((affineFibre q f v t).ncard : ℂ) =
      ∑ y : Vec k M, if y ∈ affineFibre q f v t then 1 else 0 := by
    let S := affineFibre q f v t
    have eq : S.toFinset = Finset.univ.filter (· ∈ S) := by ext; simp
    rw [Set.ncard_eq_toFinset_card',eq,Finset.natCast_card_filter]
  simp_rw [count,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases member : eval (Fin.snoc y 1) q = 0 ∧ eval (Fin.snoc y 1) f = 0
  · simp [affineFibre,member.1,member.2,mul_ite]
  · have no (t : k) : y ∉ affineFibre q f v t := fun hy ↦ member ⟨hy.1,hy.2.1⟩
    simp [member,no]

/-- Uniform recovery of the desired Fourier exponent once compact cohomology
of the actual twisted affine phase vanishes above the specified degree. -/
theorem affinePhase_bound_of_cutoff (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (M : ℕ) : ∃ (p₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (q f : Poly k (M+1)) (v : Vec k M) (ψ : AddChar k ℂ) (u : ℕ),
      q.IsHomogeneous 2 → f.IsHomogeneous 3 → ψ ≠ 1 →
      (∀ i > u, H.rank (affinePhase q f v) ψ 0 i = 0) →
      ‖phaseSum ψ {y | eval (Fin.snoc y 1) q = 0 ∧ eval (Fin.snoc y 1) f = 0} (dot v)‖ ≤
        C * residueSize k ^ ((u : ℝ)/2) := by
  obtain ⟨B,bounded⟩ := affinePhase_bounded M
  obtain ⟨C,p₀,h⟩ := extensionSum_of_geometricRank H trace betti B
  refine ⟨max 2 p₀,(C:ℝ)+1,by positivity,fun k _ _ large q f v ψ u hq hf nt cutoff ↦ ?_⟩
  let ι := Algebra.ofId k (Alg k)
  have res := h k 0 M (affinePhase q f v) ψ ((le_max_right ..).trans_lt large) (by omega)
    (affinePhase_definedOver q f v) (bounded k q f v hq hf) nt k ι 0
  dsimp only at res
  rw [show extendVec ι.toRingHom (0 : Vec k 0) = 0 from Subsingleton.elim ..] at res
  rw [← affinePhase_sum]
  exact (res.1 u cutoff).trans (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (by unfold residueSize; positivity) _))

/-- The three cone-dimension hypotheses of the all-sections lemma, including
the dimension of the singular locus at every algebraic parameter. -/
def fibreDimensions (q f : Poly k (M+1)) (v : Vec k M) (a : ℕ) : Prop :=
  let Q := geometric q
  let F := geometric f
  let z₀ := X (Fin.last M)
  let V := rename (Fin.castAdd 1) (geometric (linForm v))
  affineDim {x | eval x Q = 0 ∧ eval x F = 0} = ↑(M-1) ∧
  affineDim (homogeneousSection Q F z₀) = ↑(M-2) ∧
  ∀ t : Alg k, let L := V - C t*z₀
               let S := homogeneousSection Q F L
               affineDim S = ↑(M-2) ∧ affineDim {x | x ∈ S ∧ (jacobian ![Q,F,L] x).rank < 3} ≤ ↑(a+1)

theorem specialization_of_fibreDimensions (H : EtaleData) (katz : Claim.singularAtInfinity H)
    (M : ℕ) (hM : M = 4 ∨ M = 5) : ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k],
    p₀ < ringChar k → ∀ (q f : Poly k (M+1)) (v : Vec k M) (a : ℕ),
    q.IsHomogeneous 2 → f.IsHomogeneous 3 → v ≠ 0 → a ≤ 1 → fibreDimensions q f v a →
    ∀ t i, M-2+a ≤ i → Function.Surjective (H.specialization q f v t i).map ∧
      (M-2+a < i → Function.Bijective (H.specialization q f v t i).map) := by
  obtain ⟨p₀,spec⟩ := katz.2.2 M hM
  refine ⟨p₀,fun k _ _ large q f v a hq hf hv ha dims ↦ ?_⟩
  apply spec k large q f v a hq hf hv ha dims.1 dims.2.1
  intro t
  refine ⟨(dims.2.2 t).1,?_⟩
  have mask (Q F L : Poly (Alg k) (M+1)) : singularCI ![Q,F,L] =
      {x | x ∈ homogeneousSection Q F L ∧ (jacobian ![Q,F,L] x).rank < 3} := by
    ext x
    simp [singularCI,homogeneousSection,Fin.forall_fin_succ]
  rw [mask]
  simpa only [Nat.cast_add,Nat.cast_one] using
    dimAtMost_of_affineDim_le _ (d := a+1) (dims.2.2 t).2

/-- The untwisted-to-twisted comparison needed to finish `Claim.allGeometricSections` can be stated on
the original affine chart, with a threshold uniform in both equations. -/
theorem allGeometricSections_of_rankCutoff (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H)
    (cutoff : ∀ M : ℕ, M = 4 ∨ M = 5 → ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k],
      p₀ < ringChar k → ∀ (q f : Poly k (M+1)) (v : Vec k M) (ψ : AddChar k ℂ) (a : ℕ),
      ψ ≠ 1 → v ≠ 0 → a ≤ 1 → q.IsHomogeneous 2 → f.IsHomogeneous 3 →
      fibreDimensions q f v a → ∀ i > M-2+a, H.rank (affinePhase q f v) ψ 0 i = 0) :
    Claim.allGeometricSections := by
  intro M hM
  obtain ⟨p,C,pos,bound⟩ := affinePhase_bound_of_cutoff H trace betti M
  obtain ⟨q₀,vanish⟩ := cutoff M hM
  refine ⟨max p q₀,C,pos,?_⟩
  intro k _ _ large q f v ψ a nt hv ha hq hf Q F z₀ V dim dim₀ fibres
  have h := vanish k ((le_max_right ..).trans_lt large) q f v ψ a nt hv ha hq hf ⟨dim,dim₀,fibres⟩
  have result := bound k ((le_max_left ..).trans_lt large) q f v ψ (M-2+a) hq hf nt h
  have h₂ : 2 ≤ M := by omega
  simpa only [Nat.cast_add,Nat.cast_sub h₂,Nat.cast_ofNat] using result

/-- The proper specialization ranks can grow with the field while all affine
ranks, weights and sums in the four listed premises stay fixed. Each rank is the
residue characteristic, so the rank bound needed for the wild-inertia test
cannot be recovered from the Betti statement about affine phases. -/
theorem properStalkRanks_uncontrolled (H : EtaleData) (katz : Claim.singularAtInfinity H)
    (trace : Claim.traceAndWeights H) (betti : Claim.uniformBetti H) (std : Claim.geometricBackground) :
    ∃ H' : EtaleData, Claim.singularAtInfinity H' ∧ Claim.traceAndWeights H' ∧
      Claim.uniformBetti H' ∧ Claim.geometricBackground ∧ @H'.rank = @H.rank ∧
      ∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (q f : Poly k (m+1)) (v : Vec k m)
        (t : Alg k) (i : ℕ), let d := (H'.specialization q f v t i).genericRank
        d = ringChar k ∧ ringChar k < 2^d := by
  let H' : EtaleData := { H with specialization := fun {k} _ _ _ _ _ _ _ _ ↦
    ⟨ringChar k,ringChar k,LinearMap.id⟩ }
  refine ⟨H',⟨katz.1,katz.2.1,fun _ _ ↦ ⟨0,?_⟩⟩,trace,betti,std,rfl,fun k _ _ _ _ _ _ _ _ ↦
    ⟨rfl,Nat.lt_two_pow_self⟩⟩
  intro k _ _ _ q f v a hq hf hv ha Q F z₀ V d₁ d₂ fibres t i hi
  exact ⟨Function.surjective_id,fun _ ↦ Function.bijective_id⟩

end DimensionGrowth.PencilSections
