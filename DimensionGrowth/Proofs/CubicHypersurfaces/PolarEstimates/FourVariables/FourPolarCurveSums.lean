/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveFrequencies
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceCentering

/-! The ternary curve frequency table with both centered endpoints on the
original field. The zero frequency keeps the full subtraction of q, even
when the curve has several geometrically irreducible components. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Module
open scoped Classical SchwartzMap
namespace DimensionGrowth

def fourPolarCurveTable : List (ℝ × ℕ) := [(1/2,0),(3/4,1),(1,2),(1,3)]

/-- The geometric part of the ternary slice test. It records the exceptional
translation fibres and their complexity in the original coordinates. -/
def fourPolarCurveSlice {k : Type} [Field k] [Fintype k] (S : Set (Vec (Alg k) 3)) (b d t : ℕ) : Prop :=
  complexity S b ∧ (∀ (σ : Alg k ≃ₐ[k] Alg k) x,extendVec σ.toRingHom x∈S ↔ x∈S) ∧ affineDim S=1 ∧
  ∃ T : Set (Vec (Alg k) 3), complexity (fourPolarCurvePairs S T) d ∧
    (∀ (σ : Alg k ≃ₐ[k] Alg k) x,extendVec σ.toRingHom x∈T ↔ x∈T) ∧
    (∀ z∉T,(S ∩ {x | x-z∈S}).Finite) ∧
    {z : Vec k 3 | geomGrid T z}.ncard≤t

private theorem curve_marginals (weil : Claim.smoothLeadingFormSum)
    {k : Type} [Field k] [Fintype k] (q f : Poly k 3) (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (qdeg : q.totalDegree=2) (fdeg : f.totalDegree=3) (top : smoothTop f)
    (prime : Nat.Coprime 3 (ringChar k)) (v : Vec k 3) :
    ‖singleFT ψ (fun x ↦ centered (f+q) Set.univ x * centered f Set.univ x) v‖ ≤
      ‖singleFT ψ (polarCenteredIndicator q f) v‖+16*residueSize k^(1/2:ℝ) := by
  have plusdeg := (totalDegree_add_eq_left_of_totalDegree_lt (show q.totalDegree<f.totalDegree by omega)).trans fdeg
  have same : atInfinity (f+q)=atInfinity f := by
    simp only [atInfinity,plusdeg,fdeg,map_add,homogeneousComponent_eq_zero 3 _ (by omega : q.totalDegree<3),add_zero]
  have left := smoothCubic_centeredFT weil ψ nontriv (f+q) plusdeg prime (same ▸ top) v
  have right := smoothCubic_centeredFT weil ψ nontriv f fdeg prime top v
  let R := residueSize k
  have rp : 0<R := Nat.cast_pos.mpr Fintype.card_pos
  rw [polarCenteredEndpoints_FT]
  apply (norm_sub_le ..).trans
  apply add_le_add le_rfl
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  change R⁻¹*_≤16*R^(1/2:ℝ)
  calc
    _ ≤ R⁻¹*((2:ℝ)^3*R^((3:ℝ)/2)+(2:ℝ)^3*R^((3:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add left right)) (inv_nonneg.mpr rp.le)
    _ = _ := by rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.rpow_add_one rp.ne'];field_simp;norm_num

theorem fourPolar_curveCenteredRows (top : Claim.topDegreeTwists) (weil : Claim.smoothLeadingFormSum) (b d t : ℕ) :
    ∃ a p : ℕ, ∃ C ≥ (1:ℝ), ∀ (k : Type) [Field k] [Fintype k], p<ringChar k →
    ∀ (q f : Poly k 3) (ψ : AddChar k ℂ), ψ≠1 → q.totalDegree=2 → f.totalDegree=3 → smoothTop f →
      fourPolarCurveSlice {x | eval x (geometric q)=0 ∧ eval x (geometric f)=0} b d t →
      rows (singleFT ψ (fun x ↦ centered (f+q) Set.univ x*centered f Set.univ x)) fourPolarCurveTable a C := by
  obtain ⟨a,p,c,cp,profile⟩ := fourPolar_curveDifferenceProfile top b d t
  let C := c+17
  refine ⟨max a 7,max p 3,C,by dsimp [C];linarith,?_⟩
  intro k _ _ large q f ψ nontriv dq df sf cert
  let X := {x | eval x (geometric q)=0 ∧ eval x (geometric f)=0}
  let V := {x : Vec k 3 | eval x q=0 ∧ eval x f=0}
  let R := residueSize k
  have rp : 0<R := Nat.cast_pos.mpr Fintype.card_pos
  have ro : 1≤R := Nat.one_le_cast.mpr Fintype.card_pos
  have cop : Nat.Coprime 3 (ringChar k) :=
    ((CharP.char_is_prime k (ringChar k)).coprime_iff_not_dvd.mpr fun divides ↦
      ((le_max_right p 3).trans_lt large).not_ge (Nat.le_of_dvd (by decide) divides)).symm
  obtain ⟨cx,stable,dim,T,ct,stabT,fib,few⟩ := cert
  obtain ⟨J,H,jc,jd,hc,hd,est⟩ := profile k ((le_max_left ..).trans_lt large) X T cx ct stable stabT dim fib few ψ nontriv
  have grid : {x | geomGrid X x}=V := by
    ext x
    change (eval (extendVec (algebraMap k (Alg k)) x) (geometric q)=0 ∧ eval (extendVec (algebraMap k (Alg k)) x) (geometric f)=0) ↔ _
    have val (g : Poly k 3) : eval (extendVec (algebraMap k (Alg k)) x) (geometric g)=algebraMap k (Alg k) (eval x g) :=
      (MvPolynomial.map_eval _ x g).symm
    simp [val,V]
  let S (i : ℝ × ℕ) : Set (Vec (Alg k) 3) := if i.2=0 then Set.univ else if i.2=1 then J else if i.2=2 then H else {0}
  let O : Chart (Alg k) 3 := ⟨[],[]⟩
  let Z : Chart (Alg k) 3 := ⟨List.ofFn MvPolynomial.X,[]⟩
  have all : complexity (Set.univ : Set (Vec (Alg k) 3)) (max a 7) := by
    have h : O.bounded 3 := by simp [O,Chart.bounded]
    simpa [O,Chart.carrier] using (Chart.complexity_carrier h).enlarge (le_max_right a 7)
  have pt : complexity ({0} : Set (Vec (Alg k) 3)) (max a 7) := by
    have h : Z.bounded 3 := by simp [Z,Chart.bounded]
    have eq : Z.carrier={0} := by ext x;simp [Z,Chart.carrier,funext_iff,Fin.forall_fin_succ]
    exact eq ▸ (Chart.complexity_carrier h).enlarge (le_max_right a 7)
  refine ⟨S,?_,?_⟩
  · intro i hi
    simp only [fourPolarCurveTable,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨by simpa [S] using all,Or.inr ⟨by decide,by simp [S,affineDim_univ]⟩⟩
    · exact ⟨by simpa [S] using jc.enlarge (le_max_left a 7),by simpa [S] using jd⟩
    · exact ⟨by simpa [S] using hc.enlarge (le_max_left a 7),by simpa [S] using hd⟩
    · exact ⟨by simpa [S] using pt,Or.inr ⟨le_rfl,by simpa [S] using
        (affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton (0 : Vec (Alg k) 3))))⟩⟩
  intro v
  have raw := est v
  rw [grid] at raw
  have marg := curve_marginals weil q f ψ nontriv dq df sf cop v
  rw [polarCenteredIndicator_FT (by decide : 2≤3) ψ nontriv q f v] at marg
  have pay (β : ℝ) (size : 1/2≤β) (amp : ‖phaseSum ψ V (dot v)-(if v=0 then (Fintype.card k:ℂ)^(3-2:ℕ) else 0)‖≤(c+1)*R^β) :
      ‖singleFT ψ (fun x ↦ centered (f+q) Set.univ x*centered f Set.univ x) v‖ ≤ C*R^β := by
    have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ro size) (by norm_num : (0:ℝ)≤16)
    exact (marg.trans (add_le_add amp h)).trans_eq (by dsimp [C];ring)
  by_cases zero : v=0
  · subst v
    refine ⟨(1,3),by simp [fourPolarCurveTable],?_,pay 1 (by norm_num) ?_⟩
    · change extendVec (algebraMap k (Alg k)) 0∈({0}:Set (Vec (Alg k) 3))
      exact funext fun _ ↦ map_zero _
    rw [ite_eq_left rfl,show 3-2=1 by decide,pow_one,Real.rpow_one,add_mul,one_mul]
    exact (norm_sub_le ..).trans (add_le_add raw.1 (Complex.norm_natCast _).le)
  have nonzero (β : ℝ) (size : 1/2≤β) (amp : ‖phaseSum ψ V (dot v)‖≤c*R^β) :=
    pay β size (by rw [ite_eq_right zero,sub_zero];exact amp.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg rp.le _)))
  by_cases first : geomGrid J v
  · by_cases second : geomGrid H v
    · exact ⟨(1,2),by simp [fourPolarCurveTable],by simpa [S,geomGrid] using second,
        nonzero 1 (by norm_num) (by simpa only [Real.rpow_one] using raw.1)⟩
    · exact ⟨(3/4,1),by simp [fourPolarCurveTable],by simpa [S,geomGrid] using first,
        nonzero _ (by norm_num) (raw.2.2 second)⟩
  · exact ⟨(1/2,0),by simp [fourPolarCurveTable],by simp [S],nonzero _ le_rfl (raw.2.1 first)⟩

/-- Poisson completion for the original pair of number-field prime ideals on
a single ternary slice satisfying the translation tests. -/
theorem fourPolar_curve_originalSum (top : Claim.topDegreeTwists) (weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K] (d u v : ℕ)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) (A : ℝ) (ao : 1≤A) :
    ∃ U ≥ (0:ℝ), ∃ p : ℕ, ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(finrank ℚ K)=B →
      ∀ (I J : Ideal (𝓞 K)) (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)], p<ringChar (𝓞 K ⧸ J) →
        ∀ (q f : Poly (𝓞 K ⧸ J) 3) (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → q.totalDegree=2 → f.totalDegree=3 → smoothTop f →
          fourPolarCurveSlice {x | eval x (geometric q)=0 ∧ eval x (geometric f)=0} d u v →
          ∀ h : Vec (𝓞 K) 3, (∀ i,h i∈I ∧ integralWidth (h i:K) (A*B)) → ∀ l : Vec (𝓞 K ⧸ J) 3,
          let red := Ideal.Quotient.mk J
          ‖∑' x,shiftProduct b w t ht h x*((centered (f+q) Set.univ (red ∘ x)*centered f Set.univ (red ∘ x))*
            ψ (dot l (red ∘ x)))‖ ≤ U*B^(4/5:ℝ) := by
  obtain ⟨a,p,c,_,profile⟩ := fourPolar_curveCenteredRows top weil d u v
  have exponents (y : ℝ × ℕ) (mem : y∈fourPolarCurveTable) : 0≤y.1 ∧ (6/5:ℝ)*y.1-y.2/5≤(4/5:ℝ) := by
    simp only [fourPolarCurveTable,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> norm_num
  obtain ⟨U,up,B₀,complete⟩ := fourPolar_twistedSum_of_dyadicRows budget K 3 a fourPolarCurveTable _ exponents b w A c ao
  refine ⟨U,up,p,B₀,?_⟩
  intro B high t tp vol I J small big distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ char q f ψ nontriv dq df sf curve
  exact complete B high t tp vol I J small big distinct ψ nontriv _ (profile _ char q f ψ nontriv dq df sf curve)

end DimensionGrowth
