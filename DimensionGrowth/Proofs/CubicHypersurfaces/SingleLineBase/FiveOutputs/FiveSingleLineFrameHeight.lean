/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineBorderHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFreeKernels
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFiveSquarePolarFrame
import Mathlib.Algebra.MvPolynomial.Funext

/-! The nine bordered rows in a descended `Claim.fiveOutputsOneLine` presentation cut out the
actual vertex. The other minors record the two-, three-, and four-normal
kernels of that same presentation. -/
public noncomputable section
open Matrix MvPolynomial Module Height
namespace DimensionGrowth.FiveSingleLine
open RankFiveSquarePolar

theorem frameMinorHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (G : Poly K 4) (L : Vec K n →ₗ[K] Vec K 5 × Vec K 4),
      let N := (LinearMap.snd K (Vec K 5) (Vec K 4)).comp L
      let P := (LinearMap.funLeft K K Fin.succ).comp N
      let Q := (LinearMap.funLeft K K (![1,2] : Fin 2 → Fin 4)).comp N
      F.IsHomogeneous 3 → G.IsHomogeneous 3 → Pi.single 0 1∉singularCone G → Function.Surjective L →
      (∀ x,eval x F=dot (L x).1 (ternarySquareCentreMap (Fin.tail (L x).2))+eval (L x).2 G) →
      planeHeight Q.ker^2*planeHeight P.ker^2*planeHeight (kernelSpace F)≤C*planeHeight N.ker*coeffHeight F^5 := by
  obtain ⟨c,hc,price⟩ := fourNormalRows_height n
  refine ⟨c^finrank ℚ K,one_le_pow₀ hc,?_⟩
  intro F G L N P Q hom cubic smooth sur form
  let A := N.toMatrix'
  let J := ((LinearMap.fst K (Vec K 5) (Vec K 4)).comp L).prod P
  let W := normalRows J
  let U := outputRows J
  let V := fromRows A U
  have a (x : Vec K n) : A*ᵥ x=(L x).2 := N.toMatrix'_mulVec x
  have w (x : Vec K n) : W*ᵥ x=P x := normalRows_apply J x
  have q (x : Vec K n) : firstTwo W*ᵥ x=Q x := funext fun i ↦ by
    fin_cases i <;> exact congrFun (w x) _
  have sa : Function.Surjective A.mulVec := fun t ↦ (sur (0,t)).imp fun v eq ↦ (a v).trans (congrArg Prod.snd eq)
  have sj : Function.Surjective J := fun t ↦ (sur (t.1,Fin.cons 0 t.2)).imp fun v eq ↦ by
    refine Prod.ext ?_ ?_
    · exact (congrArg Prod.fst eq : (L v).1=t.1)
    change Fin.tail (L v).2=t.2
    rw [eq,Fin.tail_cons]
  obtain ⟨sw,sq',_,_⟩ := groundFrame_kernels J sj
  have weight (i : Fin 5) : hessianWeights K i≠0 := by fin_cases i <;> norm_num [hessianWeights]
  have sv : Function.Surjective V.mulVec := by
    intro t
    obtain ⟨v,hv⟩ := sur (fun i ↦ t (.inr i)/hessianWeights K i,t ∘ Sum.inl)
    refine ⟨v,funext fun i ↦ ?_⟩
    rw [show V=fromRows A U from rfl,fromRows_mulVec]
    cases i with
    | inl i => exact congrFun ((a v).trans (congrArg Prod.snd hv)) i
    | inr i =>
      change (outputRows J*ᵥv) i=_
      rw [outputRows_apply]
      change hessianWeights K i*(L v).1 i=_
      rw [hv];exact mul_div_cancel₀ _ (weight i)
  have ind {ι : Type} [Fintype ι] (M : Matrix ι (Fin n) K) (onto : Function.Surjective M.mulVec) : LinearIndependent K M.row :=
    linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank,M.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp onto])
  have minor {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι (Fin n) K) (onto : Function.Surjective M.mulVec) : rowMinor M≠0 := by
    obtain ⟨b,nb⟩ := some_minor_ne_zero M (ind M onto)
    exact fun z ↦ nb (congrFun z b)
  have est := price K F A W U hom sa (minor _ sa) (minor _ sw) (minor _ sv) (minor _ sq') (by
    intro v hv i j
    exact rows_of_polarValues J hom v (freePolar cubic L form ((a v).symm.trans hv)) i j)
  have vertex : V.mulVecLin.ker=kernelSpace F := by
    rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv
      have zero : (fromRows A U)*ᵥv=0 := hv
      rw [fromRows_mulVec] at zero
      have normal : (L v).2=0 := (a v).symm.trans (funext fun i ↦ congrFun zero (.inl i))
      have coeff : (L v).1=0 := by
        funext i
        have h : (outputRows J*ᵥv) i=0 := congrFun zero (.inr i)
        rw [outputRows_apply] at h
        exact (mul_eq_zero.mp h).resolve_left (weight i)
      change polar F v=0
      apply MvPolynomial.funext
      intro x
      rw [freePolar cubic L form normal,coeff,map_zero]
      exact zero_dotProduct _
    · have rank := V.mulVecLin.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr sv,finrank_top,finrank_fintype_fun_eq_card,finrank_fin_fun] at rank
      have eff := fiveSingleLineRadicalModel_effective (F:=F) ⟨G,cubic,smooth,L,sur,form⟩
      have h := (vertex_kernel_rank F).2
      simp only [Fintype.card_sum,Fintype.card_fin] at rank
      omega
  have nk : A.mulVecLin.ker=N.ker := Submodule.ext fun x ↦ (a x).congr_left
  have pk : W.mulVecLin.ker=P.ker := Submodule.ext fun x ↦ (w x).congr_left
  have qk : (firstTwo W).mulVecLin.ker=Q.ker := Submodule.ext fun x ↦ (q x).congr_left
  rw [←nk,←pk,←qk,←vertex,commonKernel_planeHeight _ (ind _ sa),commonKernel_planeHeight _ (ind _ sw),
    commonKernel_planeHeight _ (ind _ sq'),sumRows_kernelHeight _ sv]
  exact est

end DimensionGrowth.FiveSingleLine
