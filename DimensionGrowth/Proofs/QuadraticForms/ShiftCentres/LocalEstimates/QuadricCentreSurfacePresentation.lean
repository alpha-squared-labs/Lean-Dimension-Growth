/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalCentre
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums
import Mathlib.LinearAlgebra.Dimension.LinearMap
import TauCeti.Algebra.MvPolynomial.Degrees

/-! A single degree-five polynomial on the normal inverse graph represents
the completed-square phase in all three normal coordinates at once. -/

public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem quadricCentre_surface_presentation {k : Type} [Field k] [Fintype k] {N : ℕ}
    (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun u ↦ eval u c) x t)
    (σ : k) (ns : σ≠0) (v : Vec k N) (l : Vec k 3) :
    ∃ P : Poly k 4,P.totalDegree≤5 ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ∀ t : Vec k 3,t 0≠0 →
      v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range →
      quadricCentredRay F ψ σ v l t = ψ (eval (Fin.snoc t ((t 0)⁻¹)) P) *
        ((quadraticChar k (σ*t 0):ℂ)^M.rank*∑ x : Vec k N,ψ (quad M x)) := by
  let T (i : Fin 3) : Poly k 4 := X (i.castAdd 1)
  have degree (i : Fin 3) : (T i).totalDegree≤1 := (totalDegree_X ..).le
  let f := M.mulVecLin
  obtain ⟨j,retract⟩ := f.range.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr f.range.injective_subtype)
  obtain ⟨s,inverse⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let J := s.comp j
  have rightInv (w : Vec k N) (hw : w∈f.range) : M *ᵥ J w=w := by
    let a : f.range := ⟨w,hw⟩
    have ja : j w=a := DFunLike.congr_fun retract a
    change f (s (j w))=w
    rw [ja]
    exact congrArg Subtype.val (DFunLike.congr_fun inverse a)
  let V (i : Fin N) : Poly k 4 := C (v i)+C σ*aeval T (B i)
  let W := (J.toMatrix'.map C) *ᵥ V
  let Q := W ⬝ᵥ (M.map C) *ᵥ W
  let D := (fun i ↦ C (l i)) ⬝ᵥ T
  let P := C σ*aeval T c+D-C ((4*σ)⁻¹)*((X 3)*Q)
  have bindDegree (S : Poly k 3) : (aeval T S).totalDegree≤S.totalDegree := by
    change (eval₂ C T S).totalDegree≤S.totalDegree
    have bound := totalDegree_eval₂_C_comp_le (D:=1) S (RingHom.id k) (f:=T) (fun i _ ↦ degree i)
    simpa using bound
  have constMul (a : k) (S : Poly k 4) : (C a*S).totalDegree≤S.totalDegree :=
    (totalDegree_mul ..).trans (by simp)
  have vDeg (i : Fin N) : (V i).totalDegree≤2 := (totalDegree_add ..).trans (max_le (by simp)
    ((constMul _ _).trans ((bindDegree _).trans (bh i).totalDegree_le)))
  have matrixDeg (A : Mat k N) (U : Fin N → Poly k 4) (d : ℕ) (bound : ∀ i,(U i).totalDegree≤d) (i : Fin N) :
      ((A.map C *ᵥ U) i).totalDegree≤d := by
    change (∑ j,C (A i j)*U j).totalDegree≤d
    exact totalDegree_finsetSum_le (fun j _ ↦ (constMul _ _).trans (bound j))
  have wDeg := matrixDeg J.toMatrix' V 2 vDeg
  have qDeg : Q.totalDegree≤4 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul ..).trans (add_le_add (wDeg i) (matrixDeg M W 2 wDeg i))
  have dDeg : D.totalDegree≤1 := totalDegree_finsetSum_le (fun i _ ↦ (constMul _ _).trans (degree i))
  have pDeg : P.totalDegree≤5 := (totalDegree_sub ..).trans (max_le
    ((totalDegree_add ..).trans (max_le ((constMul _ _).trans ((bindDegree _).trans (ch.totalDegree_le.trans (by decide))))
      (dDeg.trans (by decide))))
    ((constMul _ _).trans ((totalDegree_mul ..).trans (by rw [totalDegree_X]; omega))))
  refine ⟨P,pDeg,?_⟩
  intro ψ nt odd t ny compatible
  let y := t 0
  let x : Vec k 4 := Fin.snoc t (y⁻¹)
  let w := v+σ • quadricZeroCentreOutputs B t
  have t₀ : t 0=y := rfl
  have read : (fun i ↦ eval x (T i))=t := by
    funext i
    change eval x (X (i.castAdd 1))=t i
    rw [eval_X]
    exact Fin.snoc_castSucc ..
  have ev (S : Poly k 3) : eval x (aeval T S)=eval t S := by
    change aeval x (aeval T S)=aeval t S
    rw [comp_aeval_apply]
    exact congrArg (fun v ↦ aeval v S) read
  have evV : eval x ∘ V=w := by
    funext i
    simp [V,w,quadricZeroCentreOutputs,ev]
  have matrixMap (A : Mat k N) : (A.map C).map (eval x)=A := by ext i j; simp
  have evW : eval x ∘ W=J w := by
    funext i
    change eval x (((J.toMatrix'.map C) *ᵥ V) i)=(J w) i
    rw [RingHom.map_mulVec,matrixMap,evV,J.toMatrix'_mulVec]
  have evQ : eval x Q=quad M (J w) := by
    rw [show Q=W ⬝ᵥ (M.map C) *ᵥ W from rfl,RingHom.map_dotProduct,evW]
    have aux : eval x ∘ (M.map C *ᵥ W)=M *ᵥ (J w) := by
      funext i
      change eval x ((M.map C *ᵥ W) i)=_
      rw [RingHom.map_mulVec,matrixMap,evW]
    rw [aux]
    rfl
  have evD : eval x D=dot l t := by
    rw [show D=(fun i ↦ C (l i)) ⬝ᵥ T from rfl,RingHom.map_dotProduct]
    simp only [Function.comp_def,eval_C,show dot l t=l ⬝ᵥ t from rfl]
    exact congrArg (fun v ↦ l ⬝ᵥ v) read
  have evP : eval x P=σ*eval t c+dot l t-quad M (J w)/(4*(σ*y)) := by
    simp only [P,map_add,map_sub,map_mul,ev,evD,evQ,eval_C,eval_X,show x 3=y⁻¹ from Fin.snoc_last ..]
    simp only [←mul_assoc,mul_inv,div_eq_mul_inv]
    ring
  have freq : quadricCentreFrequency M B 0 v t 0 σ 0=w := by simp [quadricCentreFrequency,w]
  have scale : quadricCentreCoefficient t 0 σ 0=σ*y := by simp [quadricCentreCoefficient,t₀]
  have eq := quadricRegularCentre_stationaryPhase ψ nt odd M sym B (fun u ↦ eval u c) 0 v t 0 l σ 0
    (by rw [scale]; exact mul_ne_zero ns ny) (J w) ((rightInv w compatible).trans freq.symm)
  have constant : quadricCentrePhase M B (fun u ↦ eval u c) 0 v t 0 l σ 0 0=σ*eval t c+dot l t := by
    simp [quadricCentrePhase,quadricZeroCentreModel,quad,dot]
  rw [scale,constant] at eq
  dsimp only at eq
  rw [←evP] at eq
  simpa only [quadricCentredRay,quadricCentrePhase,zero_mul,add_zero,model,x] using eq

end DimensionGrowth
