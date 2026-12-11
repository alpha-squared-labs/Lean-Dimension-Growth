/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilResidueRows
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.OrdinaryOpenCutoff
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularOppositeEndpoints
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.PoissonBudget
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid

/-! Ordinary shifts in the count for large regular binary pencils, at both prescribed prime ideals. The
finite cutoff and determinant open are retained for the vertex estimate. -/
public noncomputable section
open MvPolynomial Module NumberField
open scoped Classical SchwartzMap
namespace DimensionGrowth.RegularPencil

theorem ordinaryCutoff (K : Type) [Field K] [NumberField K] (m n d b : ℕ) (hm : 5≤m)
    (hn : 5≤n) (C : ℝ) (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K))
    (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1)
    (A : ℝ) (one : 1≤A) :
    ∃ U B₀ : ℝ, 0≤U ∧ ∀ B ≥ B₀, ∀ t : ℝ, 0<t → t^(finrank ℚ K)=B →
      let W := cutoffProduct (m:=n) basis u t
      (Function.support W).Finite → (∀ x,W x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) →
        ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly (𝓞 K) n) (ψ : AddChar k ℂ), ψ≠1 → 3<ringChar k →
          let G := map (Ideal.Quotient.mk J) F
          G.IsHomogeneous 3 → pencilCase G m Pencil.regular → residueEstimates G m C d b →
          ∃ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)),
            admissibleOpen H O (n+(2+m+1)) ∧
            let S := {x : Vec k n | geomGrid O x}
            (∀ l, let T := singleFT ψ (centered G S) l
              (¬(∀ v∈vertex G,dot l v=0) → T=0) ∧
                ‖T‖≤residueSize k^(((n-(m+2):ℕ):ℝ)+((m:ℝ)/2+2))) ∧
            ∃ f : Vec (𝓞 K) n →₀ ℝ,
              (∀ x,f x=W x*(centered G S ((Ideal.Quotient.mk J) ∘ x)).re) ∧
              (∀ x∈f.support,∀ i,integralWidth (x i:K) (A*B)) ∧
              ∀ D : Finset (Vec (𝓞 K) n), (D : Set _) ⊆ shiftPool (K:=K) n I B →
                (∀ h∈D,(Ideal.Quotient.mk J) ∘ h∉vertex G) →
                (∑ h∈D,|finiteShiftPair f f h|)/(B^(1/5:ℝ))^n ≤ U*B^((n:ℝ)-16/5) := by
  obtain ⟨a,ha,T₁,count⟩ := SixRegular.low_shift_countAt m hm K n
  let M := max 0 C+2
  have hM : 1≤M := by dsimp only [M]; linarith [le_max_left 0 C]
  let e := n+(2+m+1)
  obtain ⟨U,T₂,positive,avg⟩ := fifthScale_ordinaryOpenCutoff
    (arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved) K n (max e d) b hn
    basis u w hw A a M one (zero_le_one.trans ha) hM
  refine ⟨U,max T₁ T₂,positive,?_⟩
  intro B high t ht vol W finite outer I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F ψ nt char G hom branch certified
  obtain ⟨H,O,adm,table⟩ := certified
  obtain ⟨first,second,single⟩ := table ψ nt
  have adm' : admissibleOpen H O (max e d) := by
    obtain ⟨complex,planes,mark,len,dims,eq,stable⟩ := adm
    exact ⟨complex.enlarge (le_max_left ..),planes,mark,len.trans (le_max_left ..),dims,eq,stable⟩
  obtain ⟨f,values,support,_,off⟩ := avg B ((le_max_right ..).trans high) t ht vol finite outer
    I J small big apart ψ nt F hom H O adm'
  refine ⟨H,O,adm,single,f,values,support,?_⟩
  intro D pool away
  obtain ⟨P,_,model,low,reg⟩ := branch
  obtain ⟨allShifts,few⟩ := count B ((le_max_left ..).trans high) I J small big apart G char hom ⟨P,model,low,reg⟩ D pool
  let ι := algebraMap k (Alg k)
  let V := extendVec ι '' vertex G
  have vtx (h : Vec k n) : geomGrid V h ↔ h∈vertex G := by
    change extendVec ι h∈extendVec ι '' vertex G ↔ _
    constructor
    · rintro ⟨y,hy,eq⟩
      exact (show y=h from funext fun i ↦ ι.injective (congrFun eq i)) ▸ hy
    · exact fun mem ↦ ⟨h,mem,rfl⟩
  have bp : 0≤B := vol ▸ pow_nonneg ht.le _
  apply off V D (fun h hh i ↦ ⟨(pool hh).1 i,(pool hh).2.1 i,
    fun v ↦ ((pool hh).2.2 i v).trans (le_mul_of_one_le_left bp hM)⟩)
    (fun h hh hit ↦ away h hh ((vtx _).mp hit)) allShifts few C 2 (by simp [M])
  · simpa only [vtx] using first.enlarge (le_max_right e d)
  · simpa only [vtx] using second

end DimensionGrowth.RegularPencil
