/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! Fixed-shift completion of the finite-field frequency rows of the polar estimates in singular
codimension at least five. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- Fixing the displacement before applying the joint grid bound adds its
entire coordinate block to the codimension of a frequency stratum. -/
theorem fixedShiftFrequency_supports (m b : ℕ) : ∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (h : Vec k m) (S : Set (Vec k m)) (j : ℕ), complexity S b → codimAtLeast S j →
    let T := (Fin.append h) '' S
    complexity T c ∧ codimAtLeast T (m+j) := by
  obtain ⟨c,images⟩ := parametrizedImage_complexity m 0 (m+m) b 1
  refine ⟨c,?_⟩
  intro k _ _ h S j cs dim T
  let F : Fin (m+m) → Poly k (m+0) := Fin.append (fun i ↦ C (h i)) (fun i ↦ X (i.castAdd 0))
  have evalF (x : Vec k m) (t : Vec k 0) : (fun i ↦ eval (Fin.append x t) (F i))=Fin.append h x := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [F]
    | right i =>
      simp only [F,Fin.append_right,eval_X]
      exact Fin.append_left x t i
  have eq : parametrizedImage S F = T := by
    ext z
    constructor
    · rintro ⟨x,hx,t,hit⟩
      exact ⟨x,hx,(evalF x t).symm.trans hit⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,Fin.elim0,evalF x _⟩
  have degree (i) : (F i).totalDegree ≤ 1 := by
    cases i using Fin.addCases <;> simp [F,-Fin.natAdd_eq_addNat]
  refine ⟨eq ▸ images k S F cs degree,?_⟩
  rcases dim with rfl | ⟨fit,hd⟩
  · exact Or.inl (Set.image_empty _)
  refine Or.inr ⟨by omega,?_⟩
  have bound := parametrizedImage_dimension S F
  rw [eq,Nat.cast_zero,add_zero] at bound
  exact (bound.trans hd).trans_eq (by rw [show m+m-(m+j)=m-j from by omega])

/-- A table of finite Fourier rows gives a bound for one specified physical
translation. The table may vary with the shift, prime, equation and offset,
with uniform complexity and amplitude. Both endpoints use their original
integral-basis product weight. -/
theorem fixedShiftPoisson_of_rows (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (m b : ℕ) (table : List (ℝ × ℕ))
    (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) (M : ℝ) (mo : 1 ≤ M) :
    ∃ U ≥ (0:ℝ), ∀ (B t : ℝ) (ht : 0<t), 2 ≤ B → t^(finrank ℚ K)=B →
      let L := B^(1/5:ℝ)
      ∀ (I J : Ideal (𝓞 K)) [J.IsMaximal] [Fintype (𝓞 K ⧸ J)] (_good : J ≠ ⊥),
        I ≠ ⊥ → IsCoprime I J → B≤(I.absNorm:ℝ)*L → B*L≤(J.absNorm:ℝ) → (J.absNorm:ℝ)≤2*B*L →
        2^(finrank ℚ K)*(M*B)<(I.absNorm:ℝ)*J.absNorm →
        letI := Ideal.Quotient.field J
        ∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → ∀ (h : Vec (𝓞 K) m),
          (∀ i, h i∈I ∧ integralWidth (h i:K) (M*B)) → ∀ (g : Vec (𝓞 K ⧸ J) m → ℂ),
          rows (singleFT ψ g) table b M →
          ‖∑' x, shiftProduct basis w t ht h x*g ((Ideal.Quotient.mk J) ∘ x)‖ ≤
            U*(∑ a ∈ table.toFinset, (J.absNorm:ℝ)^a.1*L^(-(a.2:ℤ))) := by
  obtain ⟨d,geom⟩ := fixedShiftFrequency_supports m b
  choose c pos byRow using fun β : ℝ ↦ budget K m d basis w M β mo
  let A := table.toFinset
  let U := ∑ a ∈ A, c a.1
  have non : 0≤U := Finset.sum_nonneg fun a _ ↦ pos _
  refine ⟨U,non,?_⟩
  intro B t ht big vol L I J _ _ good small primes scale low high apart
  let _ := Ideal.Quotient.field J
  intro ψ nontriv h box g data
  obtain ⟨S,classes,cover⟩ := data
  choose pick enum loc size using cover
  let k := 𝓞 K ⧸ J
  let red := Ideal.Quotient.mk J
  let r := red ∘ h
  let ι := algebraMap k (Alg k)
  let H : Finset (Vec (𝓞 K) m) := {h}
  let Z := H × Vec (dualIdeal J) m
  let ρ (z : Z) := poissonResidue J good ψ (AddChar.IsPrimitive.of_ne_one nontriv) z.1.val z.2
  let W (z : Z) := ‖normalizedPoissonWeight basis w J L t ht z.1.val z.2‖
  let branch (a : ℝ × ℕ) (z : Vec k (m+m)) :=
    if front z=r ∧ pick (back z)=a then singleFT ψ g (back z) else 0
  let mass (a : ℝ × ℕ) (z : Z) := W z*‖branch a (ρ z)‖
  have lp : 0 < L := Real.rpow_pos_of_pos (by linarith : 0<B) _
  have normCard : residueSize (𝓞 K ⧸ J) = (J.absNorm:ℝ) := by
    change (Fintype.card (𝓞 K ⧸ J):ℝ)=(J.absNorm:ℝ)
    rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have each (a : ℝ × ℕ) (ha : a∈A) : Summable (mass a) ∧
      (∑' z, mass a z) ≤ U*((J.absNorm:ℝ)^a.1*L^(-(a.2:ℤ)))/L^m := by
    let T := (Fin.append (extendVec ι r)) '' S a
    obtain ⟨complex,cod⟩ := geom (Alg k) (extendVec ι r) (S a) a.2
      (classes a (List.mem_toFinset.mp ha)).1 (classes a (List.mem_toFinset.mp ha)).2
    have sup (z : Vec k (m+m)) (off : ¬geomGrid T z) : branch a z=0 := by
      apply ite_eq_right
      rintro ⟨first,chosen⟩
      apply off
      refine ⟨extendVec ι (back z),chosen ▸ loc _,?_⟩
      rw [←first]
      funext i; cases i using Fin.addCases <;> simp [ι,front,back,extendVec,-Fin.natAdd_eq_addNat]
    have amp (z) : ‖branch a z‖ ≤ M*(J.absNorm:ℝ)^a.1 := by
      dsimp only [branch]; split
      · rename_i on
        simpa only [on.2,normCard] using size (back z)
      · rw [norm_zero]; exact mul_nonneg (zero_le_one.trans mo) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have cert := byRow a.1 B (1/5) t ht big (by norm_num) (by norm_num) vol I J good small primes
      scale low high apart ψ nontriv H (by simpa only [H,Finset.mem_singleton,forall_eq] using box)
      T (m+a.2) (branch a) complex cod sup amp
    refine ⟨cert.1,cert.2.1.trans ?_⟩
    have replace : c a.1 ≤ U := Finset.single_le_sum (f := fun x : ℝ × ℕ ↦ c x.1) (fun x _ ↦ pos _) ha
    have eq : L^(-((m+a.2:ℕ):ℤ))=L^(-(a.2:ℤ))/L^m := by
      rw [Nat.cast_add,neg_add_rev,zpow_add₀ lp.ne',zpow_neg L (m:ℤ),zpow_natCast,div_eq_mul_inv]
    change c a.1*(J.absNorm:ℝ)^a.1*L^(-((m+a.2:ℕ):ℤ)) ≤ _
    rw [eq]
    calc _ ≤ U*(J.absNorm:ℝ)^a.1*(L^(-(a.2:ℤ))/L^m) :=
             mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right replace
               (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (div_nonneg (zpow_nonneg lp.le _) (pow_nonneg lp.le _))
         _ = _ := by ring
  let f (z : Z) := W z*‖singleFT ψ g (back (ρ z))‖
  have split : f = fun z ↦ ∑ a ∈ A, mass a z := by
    funext z
    have zz : z.1.val=h := Finset.mem_singleton.mp z.1.property
    have first : front (ρ z)=r := by funext i; simp [ρ,poissonResidue,front,r,red,zz]
    let a := pick (back (ρ z))
    have mem : a∈A := List.mem_toFinset.mpr (enum _)
    rw [Finset.sum_eq_single_of_mem a mem]
    · change W z*‖singleFT ψ g (back (ρ z))‖ = W z*‖branch a (ρ z)‖
      simp only [branch,first,a,and_self,ite_true]
    · intro v _ ne
      change W z*‖branch v (ρ z)‖=0
      have miss : pick (back (ρ z)) ≠ v := Ne.symm ne
      simp [branch,miss]
  have physical := shiftKernelAverage_le_poissonMass basis w J good ψ nontriv (fun _ ↦ g) H L t lp ht
  have bound : ‖∑' x, shiftProduct basis w t ht h x*g (red ∘ x)‖/L^m ≤ ∑' z,f z := by
    simpa only [H,Finset.sum_singleton,shiftProduct,f,W,ρ,red,Function.comp_def] using physical.2
  rw [split,Summable.tsum_finsetSum (fun a ha ↦ (each a ha).1)] at bound
  have total := bound.trans (Finset.sum_le_sum (fun a ha ↦ (each a ha).2))
  rw [←Finset.sum_div,←Finset.mul_sum] at total
  exact (div_le_div_iff_of_pos_right (pow_pos lp _)).mp total

end DimensionGrowth
