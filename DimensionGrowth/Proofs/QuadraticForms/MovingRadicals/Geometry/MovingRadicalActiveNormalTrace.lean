/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalActiveNormalCurve
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalClosedTrace
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalInverseTrace
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPairCentreCount
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SquareMomentCubic
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The signed compatibility graph realizes each original fixed scalar pair on a principal chart. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay
variable {k : Type} [Field k] {N r d : ℕ}

theorem activeNormalTrace [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (P : Pencil k N) (I : Fin r ↪ Fin N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (E : Poly k 2) (form : E.IsHomogeneous d) (pos : 0<d) (h w : Vec k (N+2)) (a : Vec k 2)
    (live : a 0*a 1*(a 0+a 1)≠0) :
    let M := EndpointOpen.ofForm E form pos
    (∀ t,M.test t → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
    ‖genericPairTerm ψ F M.test M.test h w a‖=residueSize k^((N:ℝ)-r/2)*
      ‖extensionSum (activeNormalTwists P I F E).family (Algebra.ofId k (Alg k)) ψ
        (Fin.append (normalParameter a h (front (n:=2) w)) (back (m:=N) w))‖ := by
  intro M chart
  let ν := pairFrequency F h w a
  let σ := a 0+a 1
  let ρ := a 1/σ
  let U := pairScale a
  let v := front (n:=2) w
  let l := back (m:=N) (n:=2) (w+U • gradientAt F h)
  let p := back (m:=N) (n:=2) h
  let z := normalParameter a h v
  let Q := principalPencil P I
  let L := normalScalar k N
  let D := (pencilPolynomial Q).det
  let mask (t : Vec k 2) := M.test t ∧ M.test (t-ρ • p) ∧ M.test (t+(1-ρ) • p)
  let hit (t : Vec k 2) := σ • (fun i ↦ eval t (P.b i))+ν∈(P.matrix t).mulVecLin.range
  let G : ℂ := (Fintype.card k:ℂ)^(N-r)*((quadraticChar k σ:ℂ)^r*(∑ b:k,ψ (b^2))^r)
  let S (t : Vec k 2) := (quadraticChar k (Q.matrix t).det:ℂ)*ψ (σ*pencilPhase Q (σ⁻¹ • (ν ∘ I)) 0 t+dot l t)
  have ns := (mul_ne_zero_iff.mp live).2
  have scalar : eval z L=σ := normalScalar_eval a h v
  have det (t : Vec k 2) : eval t D=(Q.matrix t).det := by rw [show D=_ from rfl,RingHom.map_det,eval_matrix]
  have sigma : ‖(quadraticChar k σ:ℂ)‖=1 := by
    rcases quadraticChar_dichotomy ns with eq|eq <;> rw [eq] <;> norm_num
  have gauss : ‖∑ b : k,ψ (b^2)‖=Real.sqrt (residueSize k) := by simpa using squareGaussian_norm ψ nt odd 1 0 one_ne_zero
  have positive : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  have rk : r≤N := by simpa using Fintype.card_le_of_embedding I
  have gn : ‖G‖=residueSize k^((N:ℝ)-r/2) := by
    simp only [G,norm_mul,norm_pow,Complex.norm_natCast,sigma,one_pow,one_mul,gauss,Real.sqrt_eq_rpow]
    change residueSize k^(N-r)*(residueSize k^(1/2:ℝ))^r=_
    rw [←Real.rpow_mul_natCast positive.le,←Real.rpow_natCast (residueSize k) (N-r),←Real.rpow_add positive,Nat.cast_sub rk]
    congr 1;ring
  have trace : extensionSum (activeNormalTwists P I F E).family (Algebra.ofId k (Alg k)) ψ (Fin.append z (back (m:=N) w))=
      ∑ t : Vec k 2,if mask t ∧ hit t then S t else 0 := by
    change extensionSum (closedNormalTwists L D (principalNormalMask E) (principalNormalPhase P I F) (principalCompatibilityForm P I F)).family _ ψ (Fin.append z (back w))=_
    rw [closedNormalTwists_trace L D _ _ _ ψ z (back w) (scalar ▸ ns)]
    simp only [scalar,det]
    apply sum_congr rfl;intro t _
    have val := principalNormalValues P I F E a h v t
    have tested : ((Q.matrix t).det≠0 ∧ eval (Fin.append z (Fin.append t ![σ⁻¹,(Q.matrix t).det⁻¹])) (principalNormalMask (N:=N) E)≠0) ↔ mask t := by
      rw [val.1];exact ⟨And.right,fun m ↦ ⟨(chart t m.1).2,m⟩⟩
    let hcheck := ∀ i,eval (Fin.append z (Fin.append t ![σ⁻¹,(Q.matrix t).det⁻¹])) (principalCompatibilityForm P I F i)=0
    have tested' : ((Q.matrix t).det≠0 ∧ eval (Fin.append z (Fin.append t ![σ⁻¹,(Q.matrix t).det⁻¹])) (principalNormalMask (N:=N) E)≠0 ∧ hcheck) ↔ mask t ∧ hit t := by
      rw [←and_assoc,tested]
      exact and_congr_right fun m ↦ compatibilityEquations_iff P I F a h v t _ ns (chart t m.1).1 (chart t m.1).2
    rw [if_congr tested' rfl rfl]
    split_ifs with keep
    swap
    · rfl
    rw [val.2]
    apply congrArg (fun x ↦ (quadraticChar k (Q.matrix t).det:ℂ)*ψ x)
    change σ*pencilPhase Q (σ⁻¹ • (ν ∘ I)) 0 t+(U • back (m:=N) (gradientAt F h)) ⬝ᵥ t+(back (m:=N) w) ⬝ᵥ t=_
    change _=σ*pencilPhase Q (σ⁻¹ • (ν ∘ I)) 0 t+(back (m:=N) w+U • back (m:=N) (gradientAt F h)) ⬝ᵥ t
    rw [add_dotProduct];abel
  rw [genericPairTerm,ite_eq_left live,normalCentre_fixedPair ψ hom M.test M.test h w _ _ ns,norm_mul,AddChar.norm_apply,one_mul,trace,←gn,←norm_mul,mul_sum]
  apply congrArg norm
  apply sum_congr rfl;intro t _
  change (if mask t then rayTangentSum ψ F t σ 1 ν l else 0)=G*(if mask t ∧ hit t then S t else 0)
  by_cases ok : mask t
  swap
  · simp [ok]
  simp only [ok,true_and,ite_true]
  rw [principalPhase ψ nt odd P model I t (chart t ok.1).1 (chart t ok.1).2 σ ns ν l]
  by_cases hit' : hit t
  · exact (ite_eq_left hit').trans (congrArg (G*·) (ite_eq_left hit')).symm
  · rw [ite_eq_right hit',ite_eq_right hit',mul_zero]

end DimensionGrowth.MovingRadical
