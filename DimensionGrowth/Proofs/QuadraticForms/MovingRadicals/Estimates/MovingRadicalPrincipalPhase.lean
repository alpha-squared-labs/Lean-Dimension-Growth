/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPrincipalGauss
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPlane
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilSplitModelExtension
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayUniformBounds

/-! The actual signed determinant and rational additive phase on the
compatible principal chart. Incompatible centres have zero tangent sum. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k] {N r : ℕ}

@[expose] def principalPencil (P : Pencil k N) (I : Fin r ↪ Fin N) : Pencil k r where
  M₀ := P.M₀.submatrix I I
  M₁ := P.M₁.submatrix I I
  sym₀ := P.sym₀.submatrix _
  sym₁ := P.sym₁.submatrix _
  b j := P.b (I j)
  bquad j := P.bquad (I j)
  C := P.C
  cubic := P.cubic

theorem principalPhase [Fintype k] [NeZero (2:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k (N+2)} (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (I : Fin r ↪ Fin N) (t : Vec k 2) (rank : (P.matrix t).rank=r) (minor : ((P.matrix t).submatrix I I).det≠0)
    (σ : k) (ns : σ≠0) (v : Vec k N) (l : Vec k 2) :
    let Q := principalPencil P I
    rayTangentSum ψ F t σ 1 v l=
      if σ • (fun i ↦ eval t (P.b i))+v∈(P.matrix t).mulVecLin.range then
        (Fintype.card k:ℂ)^(N-r)*((quadraticChar k σ:ℂ)^r*(∑ z : k,ψ (z^2))^r)*
          ((quadraticChar k (Q.matrix t).det:ℂ)*ψ (σ*pencilPhase Q (σ⁻¹ • (v ∘ I)) 0 t+dot l t))
      else 0 := by
  intro Q
  let A := P.matrix t
  let b := fun i ↦ eval t (P.b i)
  let B := σ • b+v
  let c := σ*eval t P.C+dot l t
  have sym : A.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  by_cases hit : B∈A.mulVecLin.range
  swap
  · rw [ite_eq_right hit]
    by_contra nz
    have eq := rayTangent_compatible ψ nt odd P model t σ 1 v l nz
    rw [one_pow,mul_one,←map_smul,←map_add] at eq
    exact hit ((radicalRestriction_zero_iff A sym B).mp eq)
  rw [ite_eq_left hit]
  have smallModel (x : Vec k r) (t : Vec k 2) : eval (Fin.append x t) Q.splitEquation=quad (Q.matrix t) x+
      dot (fun i ↦ eval t (Q.b i)) x+eval t Q.C := by
    rw [eval_splitEquation,show front (n:=2) (Fin.append x t)=x from funext (Fin.append_left x t),
      show back (m:=r) (Fin.append x t)=t from funext (Fin.append_right x t)]
  have eq (m : ℕ) (A : Mat k m) (b v x : Vec k m) (c₀ c₁ : k) :
      σ*(quad A x+dot b x+c₀)+dot v x+c₁=σ*quad A x+dot (σ • b+v) x+(σ*c₀+c₁) := by
    change _=σ*quad A x+((σ • b+v) ⬝ᵥ x)+_
    rw [add_dotProduct,smul_dotProduct];change σ*(quad A x+b ⬝ᵥ x+c₀)+v ⬝ᵥ x+c₁=_;simp only [smul_eq_mul];ring
  have orig : rayTangentSum ψ F t σ 1 v l=∑ x,ψ (σ*quad A x+dot B x+c) := by
    simp only [rayTangentSum,one_smul,model,eq,B,A,b,c]
  have small : rayTangentSum ψ Q.splitEquation t σ 1 (v ∘ I) l=∑ y,ψ (σ*quad (A.submatrix I I) y+dot (B ∘ I) y+c) := by
    simp only [rayTangentSum,one_smul,smallModel,eq];rfl
  rw [orig,principalGaussIntegral A sym I rank minor ψ σ c B hit,←small,regularTangent_plane ψ nt odd Q smallModel ns
    (show ZeroCentre.regularMember Q t from minor)]
  simp only [mul_assoc]

end DimensionGrowth.MovingRadical
