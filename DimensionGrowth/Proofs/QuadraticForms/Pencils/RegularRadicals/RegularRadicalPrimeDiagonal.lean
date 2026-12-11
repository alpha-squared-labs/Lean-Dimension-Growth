/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalSingleTransform
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilDiagonal
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilDiagonal
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid

/-! The diagonal in the original number-field lattice in the count for pencils regular modulo the
common radical. The completion uses the exponent n − 6/5 at the prescribed large prime. -/
public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical SchwartzMap
namespace DimensionGrowth.RegularRadical

/-- The actual regular-radical single transform gives C(0) ≪ B^n/N(J)
at every suitable fifth-scale prime. Both the vertex support and the
masked function are pulled back through the same residue-field quotient. -/
theorem primeDiagonal {K : Type} [Field K] [NumberField K] (n N m : ℕ) (_seven : 7 ≤ N)
    (four : 4 ≤ m) (active : m < N) (smallRadical : N ≤ m+3) (fits : N+2 ≤ n)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (one : 1≤A) :
    ∃ C ≥ (0:ℝ), ∃ B₀, ∀ B≥B₀,∀ (t : ℝ), 0<t → t^(finrank ℚ K)=B →
      ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      let k := 𝓞 K ⧸ J
      ∀ [Fintype k] (P : Pencil k N), m + finrank k P.commonRadical = N →
      ∀ (F : Poly k (N+2)), (∀ x t,eval (Fin.append x t) F = quad (P.matrix t) x +
        dot (fun i ↦ eval t (P.b i)) x + eval t P.C) →
      ∀ (L : Vec k n →ₗ[k] Vec k (N+2)) (R : Vec k (N+2) →ₗ[k] Vec k n), (∀ y,L (R y)=y) →
      let G := linearPullback L F
      let O := L ⁻¹' P.regularRadicalMask
      effective G=N+2 → ∀ (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠2 →
      let W := cutoffProduct (m:=n) b u t
      ∀ a : Vec (𝓞 K) n →₀ ℝ, (∀ x,a x=W x*(centered G O ((Ideal.Quotient.mk J) ∘ x)).re) →
        ((a.support : Set _)⊆physicalShiftBox K n (A*B)) → ∑ x∈a.support,(a x)^2 ≤ C*B^n/(J.absNorm:ℝ) := by
  let β : ℝ := (n-(N+2):ℕ) + ((N:ℝ)+1-m/2)
  have nwide : (N:ℝ)+2≤n := by exact_mod_cast fits
  have msmall : (m:ℝ)≤N := by exact_mod_cast active.le
  have mwide : (4:ℝ)≤m := by exact_mod_cast four
  have fsmall : (N:ℝ)≤m+3 := by exact_mod_cast smallRadical
  have posβ : 0<β := by dsimp [β]; push_cast [Nat.cast_sub fits]; linarith
  let table : List (ℝ × ℕ) := [(0,0),(β,n-(N+2))]
  have cap (r) (hr : r∈table) : 0≤r.1 ∧ (6/5:ℝ)*r.1-r.2/5≤(n:ℝ)-6/5 := by
    simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · constructor <;> dsimp <;> linarith
    · refine ⟨posβ.le,?_⟩
      dsimp [β]; push_cast [Nat.cast_sub fits]; linarith
  obtain ⟨v,vp,B₁,complete⟩ := fourPolar_twistedSum_of_dyadicRows
    (arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved) K n (n+(n+1)+1) table _ cap b w A 1 one
  let H := ((3:ℝ)^finrank ℚ K*A)^n
  have hp : 0≤H := pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans one)) _
  refine ⟨2*v+2*H,by positivity,max 2 B₁,?_⟩
  intro B large t ht vol I J small big dis
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ P width F model L R split G O eff ψ nt odd W a values support
  let g := centered G O
  let red (x : Vec (𝓞 K) n) := (Ideal.Quotient.mk J) ∘ x
  let q := (J.absNorm:ℝ)
  have bo : 1≤B := by linarith [(le_max_left 2 B₁).trans large]
  have bp := zero_lt_one.trans_le bo
  have qp : 0<q := (Real.rpow_pos_of_pos bp _).trans_le big.2.2.1
  have card : Fintype.card k=J.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have kernel := surjectiveQuotient_vertex_of_effective L (fun z ↦ ⟨R z,split z⟩) F (F:=G) rfl eff
  have localRows := RegularPencil.supportedRows fits β posβ G eff O ψ
    (fun l ↦ by rw [kernel]; exact P.regularRadicalSingleTransform_pullback width F model L R split ψ nt odd l)
  have zeroWidth : integralWidth (0:K) (A*B) := ⟨isIntegral_zero,fun p ↦ by simp [finrank_pos.ne',mul_nonneg (zero_le_one.trans one) bp.le]⟩
  have completed := complete B ((le_max_right ..).trans large) t ht vol I J small big dis ψ nt g localRows
    (0 : Vec (𝓞 K) n) (fun i ↦ ⟨I.zero_mem,by simpa using zeroWidth⟩) 0
  have signed : ‖∑' x,shiftProduct b w t ht 0 x*g (red x)‖≤v*B^((n:ℝ)-6/5) := by
    simpa [red,dot] using completed
  have term (x) : shiftProduct b w t ht 0 x*g (red x)=((W x*a x:ℝ):ℂ) := by
    rw [shiftProduct_zero b u w (fun z ↦ (hw z).1)]
    change ((W x)^2:ℝ)*centered G O (red x)=((W x*a x:ℝ):ℂ)
    rw [←centered_ofReal_re G O (red x),values,←Complex.ofReal_mul]
    exact congrArg ((↑) : ℝ → ℂ) (by ring)
  simp_rw [term] at signed
  rw [tsum_eq_sum (s:=a.support) (fun x hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]),←Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs] at signed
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
  have scale : B^((n:ℝ)-6/5)*q ≤ 2*B^n := calc
    _ ≤ B^((n:ℝ)-6/5)*(2*B^(6/5:ℝ)) := mul_le_mul_of_nonneg_left big.2.2.2 (Real.rpow_nonneg bp.le _)
    _ = 2*B^n := by rw [mul_left_comm,←Real.rpow_add bp,sub_add_cancel,Real.rpow_natCast]
  calc
    _ ≤ ∑ x∈a.support,(W x*a x+2/q) := Finset.sum_le_sum fun x _ ↦ each x
    _ ≤ v*B^((n:ℝ)-6/5)+(H*B^n)*(2/q) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add ((le_abs_self _).trans signed) (mul_le_mul_of_nonneg_right count (by positivity))
    _ ≤ (2*v+2*H)*B^n/q := by
      apply (le_div_iff₀ qp).mpr
      rw [add_mul,mul_assoc (H*B^n),div_mul_cancel₀ _ qp.ne']
      nlinarith only [mul_le_mul_of_nonneg_left scale vp]

end DimensionGrowth.RegularRadical
