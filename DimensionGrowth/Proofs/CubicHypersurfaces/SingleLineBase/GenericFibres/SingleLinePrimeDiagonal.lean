/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineDyadicPrime
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarDyadicSums
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftPrime
import Mathlib.NumberTheory.LegendreSymbol.Complex
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The `Claim.singleLineSmallFibers` single transform on the original number-field lattice.
Completion on the frequency support gives a signed sum of size B^(n-2)
for any number of vertex coordinates. The same mask gives a second
moment of size B^n/N(J) at the prime used for the pair transform. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical SchwartzMap
namespace DimensionGrowth

private theorem singleLine_frequencyRows {k : Type} [Field k] [Fintype k] {n d : ℕ}
    (hn : 8≤n) (S : Set (Vec (Alg k) n)) (size : complexity S d) (cod : codimAtLeast S (n-8))
    (g : Vec k n → ℂ) (a : ℝ) (estimate : ∀ l,‖g l‖≤a*residueSize k^(n-3) ∧ (¬geomGrid S l → g l=0)) :
    rows g [(0,0),((n-3:ℕ),n-8)] (max d (n+1)) (max 1 a) := by
  let Z (row : ℝ × ℕ) : Set (Vec (Alg k) n) := if row.1=0 then Set.univ else S
  have positive : ((n-3:ℕ):ℝ)≠0 := by exact_mod_cast (show n-3≠0 by omega)
  let c : Chart (Alg k) n := ⟨[],[]⟩
  have cx : complexity (Set.univ : Set (Vec (Alg k) n)) (n+1) :=
    ⟨by omega,[c],by simp,by simp [c,Chart.bounded],by simp [c,Chart.carrier]⟩
  refine ⟨Z,?_,?_⟩
  · intro row member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · simp only [Z,ite_true]
      exact ⟨cx.enlarge (le_max_right ..),Or.inr ⟨by omega,by simp [affineDim_univ]⟩⟩
    · simpa only [Z,ite_eq_right positive] using And.intro (size.enlarge (le_max_left d (n+1))) cod
  · intro l
    by_cases on : geomGrid S l
    · refine ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),?_,?_⟩
      · simpa [Z,positive,geomGrid] using on
      · rw [Real.rpow_natCast]
        exact (estimate l).1.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (Nat.cast_nonneg _) _))
    · refine ⟨_,List.mem_cons_self,by simp [Z],?_⟩
      simp [(estimate l).2 on,zero_le_one.trans (le_max_left 1 a)]

/-- At the actual dyadic pair, all original vertices are allowed. The masked
first and second moments use the same open as the original-box deletions. -/
theorem singleLine_primeDiagonal {K : Type} [Field K] [NumberField K] (n f d : ℕ)
    (lo : 4≤f) (fits : f+4≤n) (C T D : ℝ) (one : 1≤D)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) :
    ∃ A ≥ (0:ℝ),∃ B₀, ∀ B≥B₀,∀ (t : ℝ), 0<t → t^(finrank ℚ K)=B →
      ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), singleLinePrimeMaskAt f F J d C T D B →
      ∀ [Fintype (𝓞 K ⧸ J)], let G := map (Ideal.Quotient.mk J) F
      let k := 𝓞 K ⧸ J
      ∃ (E : Endpoint k (f+4) f 4) (L : Vec k n →ₗ[k] Vec k (f+4)) (U : Set (Vec (Alg k) n)),
        Function.Surjective L ∧ G=linearPullback L E.F ∧
        (∃ li : LinearIndependent (Alg k) E.H,let M := endpointNormalForms E li
          singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) ∧
        (∀ y∈E.normalOpen,(fun i ↦ eval y (E.H i))≠0) ∧ complexity E.openSet d ∧
        (∀ x,geomGrid U x ↔ geomGrid E.openSet (L x)) ∧ complexity U d ∧ complexity Uᶜ d ∧ codimAtLeast Uᶜ 2 ∧
        let O := {y | geomGrid U y}
        let red (x : Vec (𝓞 K) n) := (Ideal.Quotient.mk J) ∘ x
        let W := cutoffProduct (m:=n) b u t
        CardBound {x : Vec (𝓞 K) n | (∀ i,integralWidth (x i:K) (D*B)) ∧ red x∉O} (C*B^(n-2)) ∧
        (∀ (h : Vec (𝓞 K) n) (V : Vec (𝓞 K) n → ℂ), (Function.support V).Finite →
          (∀ x,‖V x‖≤1) → (∀ x,V x≠0 → ∀ i,integralWidth (x i:K) (D*B) ∧ integralWidth ((x+h) i:K) (D*B)) →
          ‖∑' x,V x*(if appendMask O (red h) (red x) then 0 else (oppositePhysicalKernel G (red h) (red x):ℂ))‖
            ≤ C*B^(n-2)/(J.absNorm:ℝ)) ∧
        ∀ a : Vec (𝓞 K) n →₀ ℝ,(∀ x,a x=W x*(centered G O (red x)).re) →
          ((a.support : Set _)⊆physicalShiftBox K n (D*B)) →
          |∑ x∈a.support,W x*a x| ≤ A*B^(n-2) ∧ ∑ x∈a.support,(a x)^2≤A*B^n/(J.absNorm:ℝ) := by
  let table : List (ℝ × ℕ) := [(0,0),((n-3:ℕ),n-8)]
  have n8 : 8≤n := by omega
  have cap (r) (hr : r∈table) : 0≤r.1 ∧ (6/5:ℝ)*r.1-r.2/5≤(n-2:ℕ) := by
    simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · simp
    · push_cast [Nat.cast_sub (show 3≤n by omega),Nat.cast_sub (show 2≤n by omega),Nat.cast_sub n8]
      constructor <;> linarith [show (8:ℝ)≤n by exact_mod_cast n8]
  obtain ⟨v,vp,B₁,complete⟩ := fourPolar_twistedSum_of_dyadicRows
    (arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved) K n (max d (n+1)) table (n-2:ℕ) cap b w D (max 1 T) one
  let H := ((3:ℝ)^finrank ℚ K*D)^n
  have hp : 0≤H := pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans one)) _
  refine ⟨2*v+2*H,by positivity,max 2 B₁,?_⟩
  intro B large t ht vol I J small big dis
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro F spec _ G k
  obtain ⟨E,L,U,S,onto,model,shape,active,mask,pull,cx,co,cod,sx,sc,ft,deleted,error⟩ := spec
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  let O := {y | geomGrid U y}
  let g := centered G O
  let red (x : Vec (𝓞 K) n) := (Ideal.Quotient.mk J) ∘ x
  let W := cutoffProduct (m:=n) b u t
  let q := (J.absNorm:ℝ)
  have bo : 1≤B := by linarith [(le_max_left 2 B₁).trans large]
  have bp := zero_lt_one.trans_le bo
  have qp : 0<q := (Real.rpow_pos_of_pos bp _).trans_le big.2.2.1
  have card : Fintype.card (𝓞 K ⧸ J)=J.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have localRows := singleLine_frequencyRows n8 S sx
    (show codimAtLeast S (n-8) from (show f-4+(n-(f+4))=n-8 by omega) ▸ sc)
    (singleFT ψ g) T (by simpa only [show n-(f+4)+f+1=n-3 by omega] using ft ψ nt)
  have zeroWidth : integralWidth (0:K) (D*B) := ⟨isIntegral_zero,fun p ↦ by simp [finrank_pos.ne',mul_nonneg (zero_le_one.trans one) bp.le]⟩
  have completed := complete B ((le_max_right ..).trans large) t ht vol I J small big dis ψ nt g localRows
    (0 : Vec (𝓞 K) n) (fun i ↦ ⟨I.zero_mem,by simpa using zeroWidth⟩) 0
  have signed : ‖∑' x,shiftProduct b w t ht 0 x*g (red x)‖≤v*B^(n-2) := by
    simpa [red,dot,Real.rpow_natCast] using completed
  refine ⟨E,L,U,onto,model,shape,active,mask,pull,cx,co,cod,deleted,error,?_⟩
  intro a values support
  have term (x) : shiftProduct b w t ht 0 x*g (red x)=((W x*a x:ℝ):ℂ) := by
    rw [shiftProduct_zero b u w (fun z ↦ (hw z).1)]
    change ((W x)^2:ℝ)*centered G O (red x)=((W x*a x:ℝ):ℂ)
    rw [←centered_ofReal_re G O (red x),values,←Complex.ofReal_mul]
    exact congrArg ((↑) : ℝ → ℂ) (by ring)
  simp_rw [term] at signed
  rw [tsum_eq_sum (s:=a.support) (fun x hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]),←Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs] at signed
  refine ⟨signed.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg bp.le _)),?_⟩
  have each (x) : (a x)^2≤W x*a x+2/q := by
    have sq : (g (red x)).re^2≤(g (red x)).re+2/q := by
      by_cases mem : red x∈O
      · have eq : g (red x)=(centeredReal G (red x):ℂ) := by rw [centeredReal_coe];simp [g,centered,mem]
        rw [eq,Complex.ofReal_re]
        simpa only [card] using centeredReal_sq G (red x)
      · simpa [g,centered,mem] using (div_nonneg (by norm_num : (0:ℝ)≤2) qp.le)
    have wt := cutoffProduct_unit (m:=n) b (fun z ↦ (hw z).2) t x
    have err := mul_le_mul_of_nonneg_right (pow_le_one₀ wt.1 wt.2 (n:=2)) (by positivity : 0≤2/q)
    rw [values]
    change (W x*(g (red x)).re)^2≤W x*(W x*(g (red x)).re)+2/q
    nlinarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg (W x)),err]
  have box := physicalShiftBox_bound K n (one_le_mul_of_one_le_of_one_le one bo)
  have count : (a.support.card:ℝ)≤H*B^n := by
    simpa only [Set.ncard_coe_finset,←mul_assoc,mul_pow,H] using (box.subset support).2
  have upper : q≤2*B^2 := big.2.2.2.trans (mul_le_mul_of_nonneg_left
    (by simpa using Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (6/5:ℝ)≤2)) (by norm_num))
  have scale : B^(n-2)*q ≤ 2*B^n := by
    have step := mul_le_mul_of_nonneg_left upper (pow_nonneg bp.le (n-2))
    rwa [←mul_left_comm,←pow_add,show n-2+2=n by omega] at step
  calc
    _ ≤ ∑ x∈a.support,(W x*a x+2/q) := Finset.sum_le_sum fun x _ ↦ each x
    _ ≤ v*B^(n-2)+(H*B^n)*(2/q) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add ((le_abs_self _).trans signed) (mul_le_mul_of_nonneg_right count (by positivity))
    _ ≤ (2*v+2*H)*B^n/q := by
      apply (le_div_iff₀ qp).mpr
      rw [add_mul,mul_assoc (H*B^n),div_mul_cancel₀ _ qp.ne']
      nlinarith only [mul_le_mul_of_nonneg_left scale vp]

end DimensionGrowth
