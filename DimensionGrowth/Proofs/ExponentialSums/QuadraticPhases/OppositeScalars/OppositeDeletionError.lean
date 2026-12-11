/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeDeletedBox
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Loss from replacing the opposite-scalar kernel on the two open
endpoints by its full-space value in an actual physical correlation. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem twoEnds_card {α : Type*} [AddCommGroup α] (U : Finset α) (h : α) (S T : Set α)
    {a : ℝ} (left : CardBound S a) (right : CardBound T a) (cover : ∀ x∈U, x∈S ∨ x+h∈T) :
    (U.card:ℝ) ≤ 2*a := by
  let p (x : α) := x+h
  have inj : Function.Injective p := (Equiv.addRight h).injective
  have maps : Set.MapsTo p (p ⁻¹' T) T := fun _ hx ↦ hx
  have pre : CardBound (p ⁻¹' T) a := ⟨Set.Finite.of_injOn maps inj.injOn right.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn p maps inj.injOn right.1)).trans right.2⟩
  have total : CardBound (U : Set _) (a+a) := (left.union pre).subset (fun x hx ↦ cover x hx)
  simpa only [Set.ncard_coe_finset,two_mul] using total.2

/-- Each correlation weight may be complex and depend on the displacement.
Its nonzero samples are supported inside the prescribed physical box at
both endpoints. The estimates are uniform even for geometric deletions. -/
theorem oppositeDeleted_physicalAt (σ : ℝ) (largePrime : 1<σ) (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 2≤n)
    (A : ℝ) (hA : 1≤A) : ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀, ∀ (Q : Ideal (𝓞 K)) (big : Q∈primeDyad K (B^σ)),
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (F : Poly (𝓞 K ⧸ Q) n), F.IsHomogeneous 3 →
      ∀ (H : Submodule (Alg (𝓞 K ⧸ Q)) (Vec (Alg (𝓞 K ⧸ Q)) n)) (O : Set (Vec (Alg (𝓞 K ⧸ Q)) n)),
        admissibleOpen H O b → ∀ (h : Vec (𝓞 K) n) (W : Vec (𝓞 K) n → ℂ),
        (Function.support W).Finite → (∀ x, ‖W x‖≤1) →
        (∀ x, W x≠0 → ∀ i, integralWidth (x i:K) (A*B) ∧ integralWidth ((x+h) i:K) (A*B)) →
        let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk Q) ∘ x
        let S := {x | geomGrid O x}
        let err := ‖∑' x : Vec (𝓞 K) n, W x*
          (if appendMask S (red h) (red x) then 0 else (oppositePhysicalKernel F (red h) (red x):ℂ))‖
        let q := (Q.absNorm:ℝ)
        err ≤ C*(B^(n-1)/q+B^(n-1)/q^2) ∧
        (3≤(hessian (geometric F) (extendVec (algebraMap (𝓞 K ⧸ Q) (Alg (𝓞 K ⧸ Q))) (red h))).rank →
          err ≤ C*(B^(n-2)/q+B^(n-1)/q^2)) := by
  obtain ⟨c,B₁,c1,box⟩ := oppositeDeleted_integralAt σ largePrime K n b hn A hA
  have cp := zero_le_one.trans c1
  refine ⟨2*c,max 1 B₁,by positivity,?_⟩
  intro B large Q big
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ F hom H O adm h W finite unit support red S err q
  let T := finite.toFinset
  let D := T.filter (fun x ↦ ¬appendMask S (red h) (red x))
  let level (x) := eval (red (x+h)) F=eval (red x) F
  let E := D.filter level
  let μ := q⁻¹
  have mp : 0≤μ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have cast : (Fintype.card (𝓞 K ⧸ Q):ℝ)=q := by
    change _=(Q.absNorm:ℝ); rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have add (x y : Vec (𝓞 K) n) : red (x+y)=red x+red y := funext fun i ↦ (Ideal.Quotient.mk Q).map_add .. 
  have active {x} (mem : x∈D) : W x≠0 ∧ ((red x)∉S ∨ (red (x+h))∉S) := by
    obtain ⟨hT,away⟩ := Finset.mem_filter.mp mem
    rw [add]
    exact ⟨finite.mem_toFinset.mp hT,not_and_or.mp away⟩
  let term (x : Vec (𝓞 K) n) := W x*(if appendMask S (red h) (red x) then 0
    else (oppositePhysicalKernel F (red h) (red x):ℂ))
  have disappear (x) (away : x∉D) : term x=0 := by
    by_cases nz : W x≠0
    · have mask : appendMask S (red h) (red x) := by
        by_contra no
        exact away (Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr nz,no⟩)
      simp [term,mask]
    · simp [term,not_ne_iff.mp nz]
  have mag : err≤(E.card:ℝ)*μ+(D.card:ℝ)*μ^2 := calc
    _ = ‖∑ x∈D,term x‖ := congrArg norm (tsum_eq_sum disappear)
    _ ≤ ∑ x∈D, ‖term x‖ := norm_sum_le ..
    _ ≤ ∑ x∈D, ((if level x then μ else 0)+μ^2) := Finset.sum_le_sum fun x hx ↦ by
      have away := (Finset.mem_filter.mp hx).2
      have realKernel : oppositePhysicalKernel F (red h) (red x)=(if level x then μ else 0)-μ^2 := by
        simp only [oppositePhysicalKernel,←add,cast,μ,level]
      rw [show term x=W x*(oppositePhysicalKernel F (red h) (red x):ℂ) from by simp only [term,away,ite_false],
        norm_mul,Complex.norm_real,Real.norm_eq_abs,realKernel]
      apply (mul_le_of_le_one_left (abs_nonneg _) (unit x)).trans
      have np : 0≤(if level x then μ else 0) := by split <;> positivity
      exact (abs_sub (if level x then μ else 0) (μ^2)).trans_eq
        (congrArg₂ (·+·) (abs_of_nonneg np) (abs_of_nonneg (sq_nonneg μ)))
    _ = _ := by rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have time := (le_max_right ..).trans large
  let oneEnd := {x : Vec (𝓞 K) n | (∀ i, integralWidth (x i:K) (A*B)) ∧ ¬geomGrid O (red x)}
  have first := box B time Q big F hom H O adm h
  have second := box B time Q big F hom H O adm (-h)
  have nD : (D.card:ℝ)≤2*(c*B^(n-1)) := by
    apply twoEnds_card D h oneEnd oneEnd first.1 second.1
    intro x hx
    obtain ⟨nz,away⟩ := active hx
    exact away.imp (fun m ↦ ⟨fun i ↦ (support x nz i).1,m⟩) (fun m ↦ ⟨fun i ↦ (support x nz i).2,m⟩)
  have combine (j : ℕ) (nE : (E.card:ℝ)≤2*(c*B^j)) :
      err≤2*c*(B^j/q+B^(n-1)/q^2) := mag.trans
    ((add_le_add (mul_le_mul_of_nonneg_right nE mp) (mul_le_mul_of_nonneg_right nD (sq_nonneg μ))).trans_eq
      (by dsimp only [μ]; ring))
  refine ⟨combine _ ((Nat.cast_le.mpr (Finset.card_filter_le ..)).trans nD),?_⟩
  intro rank
  let ι := algebraMap (𝓞 K ⧸ Q) (Alg (𝓞 K ⧸ Q))
  have neg : extendVec ι (red (-h))= -extendVec ι (red h) := by
    funext i; exact (ι.comp (Ideal.Quotient.mk Q)).map_neg (h i)
  have rankNeg := (neg ▸ cubicHessian_rank_neg (hom.map ι) (extendVec ι (red h)))
  apply combine
  apply twoEnds_card E h _ _ (first.2 rank) (second.2 (rank.trans_eq rankNeg.symm))
  intro x hx
  obtain ⟨ind,eq⟩ := Finset.mem_filter.mp hx
  obtain ⟨nz,away⟩ := active ind
  rcases away with xbad|ybad
  · exact Or.inl ⟨⟨fun i ↦ (support x nz i).1,xbad⟩,eq⟩
  · refine Or.inr ⟨⟨fun i ↦ (support x nz i).2,ybad⟩,?_⟩
    change eval (red (x+h+ -h)) F=eval (red (x+h)) F
    simpa only [add_neg_cancel_right] using (show eval (red x) F=eval (red (x+h)) F from eq.symm)

theorem oppositeDeleted_physical (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 2≤n)
    (A : ℝ) (hA : 1≤A) : ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀, ∀ (Q : Ideal (𝓞 K)) (big : Q∈primeDyad K (B^(6/5:ℝ))),
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (F : Poly (𝓞 K ⧸ Q) n), F.IsHomogeneous 3 →
      ∀ (H : Submodule (Alg (𝓞 K ⧸ Q)) (Vec (Alg (𝓞 K ⧸ Q)) n)) (O : Set (Vec (Alg (𝓞 K ⧸ Q)) n)),
        admissibleOpen H O b → ∀ (h : Vec (𝓞 K) n) (W : Vec (𝓞 K) n → ℂ),
        (Function.support W).Finite → (∀ x, ‖W x‖≤1) →
        (∀ x, W x≠0 → ∀ i, integralWidth (x i:K) (A*B) ∧ integralWidth ((x+h) i:K) (A*B)) →
        let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk Q) ∘ x
        let S := {x | geomGrid O x}
        let err := ‖∑' x : Vec (𝓞 K) n, W x*
          (if appendMask S (red h) (red x) then 0 else (oppositePhysicalKernel F (red h) (red x):ℂ))‖
        let q := (Q.absNorm:ℝ)
        err ≤ C*(B^(n-1)/q+B^(n-1)/q^2) ∧
        (3≤(hessian (geometric F) (extendVec (algebraMap (𝓞 K ⧸ Q) (Alg (𝓞 K ⧸ Q))) (red h))).rank →
          err ≤ C*(B^(n-2)/q+B^(n-1)/q^2)) :=
  oppositeDeleted_physicalAt (6/5) (by norm_num) K n b hn A hA

end DimensionGrowth
