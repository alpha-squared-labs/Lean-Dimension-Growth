/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalCompatibilityMap
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalActiveScale
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalClosedInverse
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPolynomials
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPolynomialValues

/-! Every geometric base fibre of the actual tangent-compatibility graph
on an active principal chart has dimension at most one. This includes
geometric scalar and displacement parameters outside the original grid. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay
variable {k : Type} [Field k] {N r d : ℕ}

@[expose] def activeNormalTwists (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)) (E : Poly k 2) :
    Twists k (normalBaseArity N) 4 2 :=
  closedNormalTwists (normalScalar k N) (pencilPolynomial (principalPencil P I)).det (principalNormalMask E)
    (principalNormalPhase P I F) (principalCompatibilityForm P I F)

theorem activeNormalTwists_size (N r d : ℕ) : ∃ b,∀ (k : Type) [Field k] (P : Pencil k N) (I : Fin r ↪ Fin N)
    (F : Poly k (N+2)) (E : Poly k 2),F.IsHomogeneous 3 → E.totalDegree≤d → (activeNormalTwists P I F E).size b := by
  obtain ⟨b,sz⟩ := closedNormalTwists_size (normalBaseArity N) N (7*(6*r+30)+7*d+8)
  refine ⟨b,?_⟩
  intro k _ P I F E hom ed
  have bounds := principalNormalDegrees P I F E hom.totalDegree_le ed
  exact sz k _ _ _ _ _ bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2
    (fun i ↦ (principalCompatibilityForm_degree P I hom i).trans (by omega))

theorem activeNormalTwists_finite (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)) (E : Poly k 2) :
    (activeNormalTwists P I F E).finiteFibres := closedNormalTwists_finite _ _ _ _ _

theorem activeNormalTwists_curve [NeZero (2:k)] [NeZero (3:k)] (P : Pencil k N) (I : Fin r ↪ Fin N)
    (F : Poly k (N+2)) (E : Poly k 2) (q : Vec k 2) (rank : (P.matrix q).rank=r)
    (minor : ((P.matrix q).submatrix I I).det≠0) (active : eta P q≠0)
    (z : Vec (Alg k) (normalBaseArity N)) : dimAtMost ((activeNormalTwists P I F E).domain z) 1 := by
  let K := Alg k
  let ι := algebraMap k K
  let P' := P.mapCoefficients ι
  let q' := extendVec ι q
  let F' := geometric F
  let a := front (m:=2) z
  let h := front (m:=N+2) (n:=N) (back (m:=2) z)
  let v := back (m:=N+2) (n:=N) (back (m:=2) z)
  let σ := a 0+a 1
  let ν := v+pairScale a • front (n:=2) (gradientAt F' h)
  let T := activeNormalTwists P I F E
  have packed : normalParameter a h v=z := by
    have pack {u v} (x : Vec K (u+v)) : Fin.append (front (n:=v) x) (back (m:=u) x)=x := Fin.append_castAdd_natAdd
    simp only [normalParameter,a,h,v,pack]
  have scalar : eval z (geometric (normalScalar k N))=σ := by
    rw [←packed]
    have id : geometric (normalScalar k N)=normalScalar K N := by simp [geometric,normalScalar]
    rw [id];exact normalScalar_eval a h v
  by_cases ns : σ=0
  · apply Or.inl
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have inv := hx.1.1
    change eval z (geometric (normalScalar k N))*x 2=1 at inv
    simp [scalar,ns] at inv
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  obtain ⟨rk,nd,ac⟩ := activeDirection_baseChange P I q rank minor active
  obtain ⟨t₀,rk₀,nd₀,incompatible⟩ := activeDirection_incompatibleScale P' I q' rk nd ac σ ns ν
  let H := principalCompatibilityForm P I F
  have mapH (i : Fin N) : geometric (H i)=principalCompatibilityForm P' I F' i := principalCompatibilityForm_map P I F i ι
  have impossible := mt (compatibilityEquations_iff P' I F' a h v t₀ 0 ns rk₀ nd₀).mp incompatible
  push Not at impossible
  obtain ⟨i,reject⟩ := impossible
  let vars : Fin (normalBaseArity N+4) → Poly K 2 := Fin.append (MvPolynomial.C ∘ z) (Fin.append X ![MvPolynomial.C σ⁻¹,0])
  let B := aeval vars (geometric (H i))
  have evalB (t : Vec K 2) : eval t B=eval (Fin.append (normalParameter a h v) (Fin.append t ![σ⁻¹,0]))
      (principalCompatibilityForm P' I F' i) := by
    rw [show B=_ from rfl,eval_substitute,mapH,packed]
    apply congrArg (fun x ↦ eval x _)
    funext j
    cases j using Fin.addCases with
    | left j => simp [vars,-Fin.natAdd_eq_addNat]
    | right j => fin_cases j <;> simp [vars,Fin.append,Fin.addCases]
  have nb : B≠0 := fun gone ↦ reject (by rw [←evalB,gone,map_zero])
  apply closedNormalTwists_curve _ _ _ _ _ z B nb
  intro x hx
  let t := front (m:=2) (n:=2) x
  let e := x 3
  have inv := hx.1.1
  change eval z (geometric (normalScalar k N))*x 2=1 at inv
  have inv₀ : x 2=σ⁻¹ := mul_left_cancel₀ ns ((scalar ▸ inv).trans (mul_inv_cancel₀ ns).symm)
  have tail : back (m:=2) (n:=2) x=![σ⁻¹,e] := by
    funext j;fin_cases j
    · exact inv₀
    · rfl
  have coords : Fin.append t ![σ⁻¹,e]=x := by rw [←tail];exact Fin.append_castAdd_natAdd
  have test := hx.2 i
  change eval (Fin.append z x) (geometric (H i))=0 at test
  rw [←coords,←packed,mapH] at test
  have read (e' : K) := principalCompatibilityForm_eval P' I F' a h v t e' i
  rw [show front (m:=2) (n:=2) x=t from rfl,evalB,read 0]
  rwa [read e] at test

end DimensionGrowth.MovingRadical
