/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularInverseTrace
public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantUniformGraph
import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! The joint graph over all nine frequency coordinates on a fixed scalar
and displacement slice has a quartic numerator and a linear denominator. -/
public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.NineRegular
variable {k : Type} [Field k]

theorem bounded (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) (σ ρ p : k)
    (ns : σ≠0) (hb : ∀ i,(B i).IsHomogeneous 2) (hc : c.IsHomogeneous 3) :
    (phase A B c σ ρ p).bounded 13 := by
  let K := Alg k
  let η := algebraMap k K
  let Z := phase A B c σ ρ p
  let t (i : Fin 3) : Poly K ((6+3)+3) := X (i.natAdd (6+3))
  let l (i : Fin 3) : Poly K ((6+3)+3) := X ((i.natAdd 6).castAdd 3)
  let v (i : Fin 6) : Poly K ((6+3)+3) := X ((i.castAdd 3).castAdd 3)
  let J := rename (Fin.natAdd (6+3) : Fin 3 → Fin ((6+3)+3)) (R:=K)
  let J' := rename (fun i : Fin 2 ↦ i.succ.natAdd (6+3)) (R:=K)
  let s := η σ
  let D := t 0*(t 0-C (η ρ*η p))*(t 0+C ((1-η ρ)*η p))
  let Q := C s*t 0
  let h (i : Fin 6) := C s*J' (geometric (B i))+v i
  let N := (C s*J (geometric c)+∑ i,l i*t i)*Q-∑ i,h i*(∑ j,C (η (A i j))*h j)
  have dt (i) : (t i).totalDegree=1 := totalDegree_X _
  have dl (i) : (l i).totalDegree=1 := totalDegree_X _
  have dv (i) : (v i).totalDegree=1 := totalDegree_X _
  have shift (a : K) : (t 0-C a).totalDegree≤1 := (totalDegree_sub ..).trans (by simp [dt])
  have plus (a : K) : (t 0+C a).totalDegree≤1 := (totalDegree_add ..).trans (by simp [dt])
  have dD : D.totalDegree≤3 := (totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_mul ..).trans (Nat.add_le_add (dt 0).le (shift _))) (plus _))
  have dQ : Q.totalDegree≤1 := (totalDegree_mul ..).trans (by simp [dt])
  have dh (i) : (h i).totalDegree≤2 := (totalDegree_add ..).trans (max_le
    ((totalDegree_mul ..).trans (by simp only [totalDegree_C,zero_add];exact (totalDegree_rename_le ..).trans ((hb i).map η).totalDegree_le))
    ((dv i).le.trans (by decide)))
  have dN : N.totalDegree≤4 := by
    apply (totalDegree_sub ..).trans (max_le _ _)
    · apply (totalDegree_mul ..).trans (Nat.add_le_add _ dQ)
      apply (totalDegree_add ..).trans (max_le _ _)
      · apply (totalDegree_mul ..).trans
        simp only [totalDegree_C,zero_add]
        exact (totalDegree_rename_le (Fin.natAdd (6+3)) (geometric c)).trans (hc.map η).totalDegree_le
      · exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (by simp [dl,dt])
    · apply totalDegree_finsetSum_le
      intro i _
      apply (totalDegree_mul ..).trans (Nat.add_le_add (dh i) (show _≤2 from ?_))
      exact totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul ..).trans (by simpa only [totalDegree_C,zero_add] using dh j)
  let W := {x : Vec K ((6+3)+3) | eval x D≠0}
  have dom : joint Z.domain=W := by ext x;simp [joint,Z,phase,momentMask,W,D,t];rfl
  have den (x : Vec K ((6+3)+3)) (hx : eval x D≠0) : eval x Q≠0 := by
    simp only [D,map_mul,mul_ne_zero_iff] at hx
    exact (show eval x Q=s*eval x (t 0) by simp [Q]) ▸ mul_ne_zero ((map_ne_zero η).mpr ns) hx.1.1
  have pull (x : Vec K ((6+3)+3)) (f : Poly k 3) : eval x (J (geometric f))=eval₂Hom η (back x) f := by
    rw [eval_rename,geometric,eval_map];rfl
  have pull' (x : Vec K ((6+3)+3)) (f : Poly k 2) :
      eval x (J' (geometric f))=eval₂Hom η ![back (m:=6+3) x 1,back (m:=6+3) x 2] f := by
    rw [eval_rename,geometric,eval_map]
    apply congrArg (fun z ↦ eval₂Hom η z f)
    funext i;fin_cases i <;> rfl
  have rep (x : Vec K ((6+3)+3)) (hx : eval x D≠0) : Z.value (front x) (back x)*eval x Q=eval x N := by
    have nz : s*x ((0:Fin 3).natAdd (6+3))≠0 := by simpa [Q,t] using den x hx
    simp only [Z,phase,N,Q,h,eval_sub,eval_mul,eval_add,eval_sum,eval_C,pull,pull',t,v,l,eval_X,
      quad,dot,Matrix.mulVec,Matrix.map_apply,dotProduct,front,back,sub_mul,div_mul_cancel₀ _ nz,s,η,K]
  let U : Chart K ((6+3)+3) := ⟨[],[D]⟩
  have domainBound : complexity W 13 := by
    rw [show W=U.carrier by ext x;simp [W,U,Chart.carrier]]
    exact ⟨by decide,[U],by change 1≤13;decide,by simp [U,Chart.bounded];omega,by simp⟩
  change complexity (joint Z.domain) _ ∧ complexity (functionGraph (joint Z.domain) _) _ ∧
    complexity (functionGraph (joint Z.domain) _) _ ∧ regOn (joint Z.domain) _ ∧ regOn (joint Z.domain) _ ∧ _
  rw [dom]
  refine ⟨domainBound,RatioLeray.principalFractionGraph_complexity (by decide) (by decide) D Q N _
      (dD.trans (by decide)) (by omega) (dN.trans (by decide)) den rep,
    RatioLeray.principalFractionGraph_complexity (by decide) (by decide) D 1 1 _ (dD.trans (by decide))
      (by simp) (by simp) (by simp) (by intro x _;simp [phase]),?_,?_,?_⟩
  · exact fun x hx ↦ ⟨N,Q,den x hx,fun y hy _ ↦ rep y hy⟩
  · exact fun x _ ↦ ⟨1,1,by simp,fun y _ _ ↦ by simp [phase]⟩
  · simp [phase]

end DimensionGrowth.NineRegular
