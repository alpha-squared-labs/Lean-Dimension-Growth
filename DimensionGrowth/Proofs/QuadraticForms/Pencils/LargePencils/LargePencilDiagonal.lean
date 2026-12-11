/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLinePrimeDiagonal
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The original-lattice diagonal for the large regular pencil. The
annihilator of the original vertex supports the single transform. -/
public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical SchwartzMap
namespace DimensionGrowth.RegularPencil

private theorem supportedRows {k : Type} [Field k] [Fintype k] {n s : ℕ}
    (fits : s≤n) (β : ℝ) (positive : 0<β) (G : Poly k n) (eff : effective G=s) (O : Set (Vec k n)) (ψ : AddChar k ℂ)
    (bounds : ∀ l, let T := singleFT ψ (centered G O) l
      (¬(∀ v∈vertex G,dot l v=0) → T=0) ∧ ‖T‖≤residueSize k^(β)) :
    rows (singleFT ψ (centered G O)) [(0,0),(β,n-s)]
      (n+(n+1)+1) 1 := by
  let V := (Fintype.linearCombination k (fun i ↦ pderiv i G)).ker
  let S := baseSpace (coordinateAnnihilator V)
  have rank := (vertex_kernel_rank G).2
  change effective G + finrank k V = n at rank
  have dim : finrank k (coordinateAnnihilator V) = s := by
    rw [←eff]
    apply Nat.add_left_cancel (n:=finrank k V)
    exact (coordinateAnnihilator_rank V).trans ((Nat.add_comm ..).trans rank).symm
  have co : codimAtLeast (S : Set (Vec (Alg k) n)) (n-s) := by
    refine Or.inr ⟨by omega,?_⟩
    rw [subspace_affineDim,baseSpace_finrank,dim,Nat.sub_sub_self fits]
  let Z (r : ℝ × ℕ) : Set (Vec (Alg k) n) := if r.1=0 then Set.univ else S
  have full : complexity (Set.univ : Set (Vec (Alg k) n)) (n+(n+1)+1) := by
    simpa using quadricZeroCentre_linearSpace_complexity (⊤ : Submodule (Alg k) (Vec (Alg k) n))
  refine ⟨Z,?_,?_⟩
  · intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · simp only [Z,ite_true]
      exact ⟨full,Or.inr ⟨by omega,by simp [affineDim_univ]⟩⟩
    · simpa only [Z,ite_eq_right positive.ne'] using And.intro (quadricZeroCentre_linearSpace_complexity S) co
  · intro l
    by_cases kill : ∀ v∈vertex G, dot l v=0
    · refine ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),?_,by simpa using (bounds l).2⟩
      have inV : l∈coordinateAnnihilator V := (mem_coordinateAnnihilator V l).mpr kill
      have hit : geomGrid (S : Set (Vec (Alg k) n)) l := Submodule.subset_span ⟨l,inV,rfl⟩
      simpa only [Z,ite_eq_right positive.ne',geomGrid] using hit
    · exact ⟨_,List.mem_cons_self,by simp [Z],by simp [(bounds l).1 kill]⟩

/-- The vertex annihilator and the single-transform exponent give the
weighted second moment on the original fifth-scale lattice. -/
theorem primeDiagonal_of_supportedTransform {K : Type} [Field K] [NumberField K] (n s : ℕ) (hn : 2≤n) (fits : s≤n)
    (β : ℝ) (posβ : 0<β) (budget : (6/5:ℝ)*β-((n-s:ℕ):ℝ)/5≤(n-2:ℕ))
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (one : 1≤A) :
    ∃ C ≥ (0:ℝ),∃ B₀, ∀ B≥B₀,∀ (t : ℝ), 0<t → t^(finrank ℚ K)=B →
      ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ [Fintype (𝓞 K ⧸ J)] (G : Poly (𝓞 K ⧸ J) n) (O : Set (Vec (𝓞 K ⧸ J) n)), effective G=s →
      ∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → (∀ l, let T := singleFT ψ (centered G O) l
        (¬(∀ v∈vertex G,dot l v=0) → T=0) ∧ ‖T‖≤residueSize (𝓞 K ⧸ J)^β) →
      let W := cutoffProduct (m:=n) b u t
      ∀ f : Vec (𝓞 K) n →₀ ℝ, (∀ x,f x=W x*(centered G O ((Ideal.Quotient.mk J) ∘ x)).re) →
        ((f.support : Set _)⊆physicalShiftBox K n (A*B)) → ∑ x∈f.support,(f x)^2≤C*B^n/(J.absNorm:ℝ) := by
  let table : List (ℝ × ℕ) := [(0,0),(β,n-s)]
  have cap (r) (hr : r∈table) : 0≤r.1 ∧ (6/5:ℝ)*r.1-r.2/5≤(n-2:ℕ) := by
    simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · simp
    · exact ⟨posβ.le,budget⟩
  obtain ⟨v,vp,B₁,complete⟩ := fourPolar_twistedSum_of_dyadicRows
    (arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved) K n (n+(n+1)+1) table (n-2:ℕ) cap b w A 1 one
  let H := ((3:ℝ)^finrank ℚ K*A)^n
  have hp : 0≤H := pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans one)) _
  refine ⟨2*v+2*H,by positivity,max 2 B₁,?_⟩
  intro B large t ht vol I J small big dis
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ G O eff ψ nt bounds W a values support
  let k := 𝓞 K ⧸ J
  let g := centered G O
  let red (x : Vec (𝓞 K) n) := (Ideal.Quotient.mk J) ∘ x
  let q := (J.absNorm:ℝ)
  have bo : 1≤B := by linarith [(le_max_left 2 B₁).trans large]
  have bp := zero_lt_one.trans_le bo
  have qp : 0<q := (Real.rpow_pos_of_pos bp _).trans_le big.2.2.1
  have card : Fintype.card (𝓞 K ⧸ J)=J.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have localRows := supportedRows fits β posβ G eff O ψ bounds
  have zeroWidth : integralWidth (0:K) (A*B) := ⟨isIntegral_zero,fun p ↦ by simp [finrank_pos.ne',mul_nonneg (zero_le_one.trans one) bp.le]⟩
  have completed := complete B ((le_max_right ..).trans large) t ht vol I J small big dis ψ nt g localRows
    (0 : Vec (𝓞 K) n) (fun i ↦ ⟨I.zero_mem,by simpa using zeroWidth⟩) 0
  have signed : ‖∑' x,shiftProduct b w t ht 0 x*g (red x)‖≤v*B^(n-2) := by
    simpa [red,dot,Real.rpow_natCast] using completed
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

/-- For the given mask and additive character, the single-transform bound
on the effective quotient and its exact vertex support bound the weighted
second moment on the original number-field lattice at the dyadic prime J. -/
theorem primeDiagonal {K : Type} [Field K] [NumberField K] (n m : ℕ) (wide : 7≤m) (fits : m+2≤n)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (one : 1≤A) :
    ∃ C ≥ (0:ℝ),∃ B₀, ∀ B≥B₀,∀ (t : ℝ), 0<t → t^(finrank ℚ K)=B →
      ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ [Fintype (𝓞 K ⧸ J)] (G : Poly (𝓞 K ⧸ J) n) (O : Set (Vec (𝓞 K ⧸ J) n)), effective G=m+2 →
      ∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → (∀ l, let T := singleFT ψ (centered G O) l
        (¬(∀ v∈vertex G,dot l v=0) → T=0) ∧ ‖T‖≤residueSize (𝓞 K ⧸ J)^(((n-(m+2):ℕ):ℝ)+((m:ℝ)/2+2))) →
      let W := cutoffProduct (m:=n) b u t
      ∀ f : Vec (𝓞 K) n →₀ ℝ, (∀ x,f x=W x*(centered G O ((Ideal.Quotient.mk J) ∘ x)).re) →
        ((f.support : Set _)⊆physicalShiftBox K n (A*B)) → ∑ x∈f.support,(f x)^2≤C*B^n/(J.absNorm:ℝ) := by
  apply primeDiagonal_of_supportedTransform n (m+2) (by omega) fits _ (by positivity) _ b u w hw A one
  push_cast [Nat.cast_sub fits,Nat.cast_sub (show 2≤n by omega)]
  have gap : (m:ℝ)+2≤n := by exact_mod_cast fits
  have width : (7:ℝ) ≤ m := by exact_mod_cast wide
  linarith

end DimensionGrowth.RegularPencil
