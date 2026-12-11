/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRankOneSurface
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroProjectiveRoots

/-! On every rational direction of a nonzero binary level the original
cubic phase restricts to a linear frequency on a plane conic. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [NeZero (2:k)] {N : ℕ}

/-- Tangential translation is allowed on the entire compatible binary
slice. The binary output and the shifted frequency may both be nonzero. -/
theorem quadricZeroCentre_compatible_direction_phase (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3)
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (d v : Vec k N) (p l : Vec k 3) (g : Vec k 2) (u ρ a : k) (n0 : ρ≠0) (n1 : ρ≠1)
    (compatible : v+u • quadricZeroCentreShift M B d p+
      (u/(ρ*(1-ρ))) • (fun i ↦ eval (a • g) (quadricZeroCentreRestriction B i))=0) :
    let h := Fin.append d p
    let w := Fin.append v l
    let q := quadricZeroLineDirection N g
    quadricZeroCentrePairPhase M B C d v p l u ρ (a • g) 0 =
      ((u*eval q F)/(ρ*(1-ρ)))*a^3+(dot w q+u*eval h (quadricZeroLineMixedPolynomial F q))*a-
        (dot w h+2*u*eval h F)*ρ+u*eval h F := by
  intro h w q
  let X := -ρ • d
  let t := flagTailLift (a • g)-ρ • p
  have constant := quadricZeroCentre_pairPhase_linear M sym B hom C d v p l u ρ n0 n1 (a • g) X
  rw [compatible,show dot (0 : Vec k N) X=0 from zero_dotProduct _,zero_add] at constant
  have first : a • q-ρ • h=Fin.append X t := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [q,quadricZeroLineDirection,h,X,-Fin.natAdd_eq_addNat]
    | right j => simp [q,quadricZeroLineDirection,h,t,map_smul,-Fin.natAdd_eq_addNat]
  have second : a • q+(1-ρ) • h=Fin.append (X+d) (t+p) := by
    rw [sub_smul,one_smul,←show a • q-ρ • h+h=a • q+(h-ρ • h) from by abel,first]
    funext i
    cases i using Fin.addCases <;> simp [h,-Fin.natAdd_eq_addNat]
  rw [←quadricZeroLine_original_pairPhase_explicit F cubic q h w u ρ a n0 n1,←constant,first,second,model,model]
  change _+dot v X+dot l t=_+dot (Fin.append v l) (Fin.append X t)
  rw [show dot (Fin.append v l) (Fin.append X t)=dot v X+dot l t from by
    simp [dot,Fin.sum_univ_add,-Fin.natAdd_eq_addNat],add_assoc]

/-- For b(g) nonzero, the residual phase on a² b(g)=μρ(1−ρ) is
affine linear in (a,ρ), with its coefficients explicit in the original
displacement, frequency and the signed output level μ. -/
theorem quadricZeroCentre_rankOne_conic_phase (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3)
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (w₀ : Vec k N) (b : Poly k 2) (quad : b.IsHomogeneous 2)
    (repr : ∀ i, quadricZeroCentreRestriction B i=w₀ i • b)
    (d v : Vec k N) (p l : Vec k 3) (g : Vec k 2) (u μ ρ a : k) (n0 : ρ≠0) (n1 : ρ≠1)
    (out : v+u • quadricZeroCentreShift M B d p=(-u*μ) • w₀)
    (level : a^2*eval g b=μ*ρ*(1-ρ)) (ng : eval g b≠0) :
    let h := Fin.append d p
    let w := Fin.append v l
    let q := quadricZeroLineDirection N g
    quadricZeroCentrePairPhase M B C d v p l u ρ (a • g) 0 =
      (u*μ*eval q F/(eval g b)+dot w q+u*eval h (quadricZeroLineMixedPolynomial F q))*a-
        (dot w h+2*u*eval h F)*ρ+u*eval h F := by
  intro h w q
  have evals : (fun i ↦ eval (a • g) (quadricZeroCentreRestriction B i))=(a^2*eval g b) • w₀ := by
    funext i
    rw [repr,smul_eq_C_mul,map_mul,eval_C,quad.eval_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  have nd := sub_ne_zero.mpr n1.symm
  have coeff : -u*μ+(u/(ρ*(1-ρ)))*(a^2*eval g b)=0 := by
    rw [level]
    field_simp [n0,nd]
    ring
  have comp : v+u • quadricZeroCentreShift M B d p+
      (u/(ρ*(1-ρ))) • (fun i ↦ eval (a • g) (quadricZeroCentreRestriction B i))=0 := by
    rw [out,evals,smul_smul,←add_smul,coeff,zero_smul]
  rw [quadricZeroCentre_compatible_direction_phase F cubic M sym B hom C model d v p l g u ρ a n0 n1 comp]
  change (u*eval q F/(ρ*(1-ρ)))*a^3+(dot w q+u*eval h (quadricZeroLineMixedPolynomial F q))*a-
    (dot w h+2*u*eval h F)*ρ+u*eval h F=_
  have radial : (u*eval q F/(ρ*(1-ρ)))*a^3=(u*μ*eval q F/eval g b)*a := by
    field_simp [n0,nd,ng]
    linear_combination u*eval q F*a*level
  rw [radial]
  ring

section
omit [NeZero (2:k)]

open scoped Classical in
/-- On a nonzero binary level every point has a unique rational
projective direction, and the radial coordinate is nonzero. -/
theorem quadricZeroCentre_nonzeroLevel_rays [Fintype k] (b : Poly k 2) (hom : b.IsHomogeneous 2)
    (c₀ : k) (unit : c₀≠0) (f : Vec k 2 → ℂ) :
    let D := ({γ : Point k 2 | eval γ.rep b≠0} : Set (Point k 2)).toFinite.toFinset
    (∑ z ∈ Finset.univ.filter (fun z : Vec k 2 ↦ eval z b=c₀),f z)=
      ∑ γ ∈ D,∑ a ∈ Finset.univ.filter (fun a : k ↦ a^2*eval γ.rep b=c₀),f (a • γ.rep) := by
  classical
  intro D
  let Q (_ : Fin 0) := (0 : Poly k 2)
  let A := quadricZeroCentreRays Q
  have all (γ : Point k 2) : γ∈A := (quadricZeroCentre_mem_rays Q γ).mpr (fun i ↦ Fin.elim0 i)
  let φ (z : Vec k 2) := if eval z b=c₀ then f z else 0
  have zero : eval (0 : Vec k 2) b=0 := by rw [eval_zero]; exact hom.coeff_eq_zero (d:=0) (by simp)
  have f0 : φ 0=0 := ite_eq_right (fun h ↦ unit (h.symm.trans zero))
  have set : Finset.univ.filter (fun z : Vec k 2 ↦ ∀ i, eval z (Q i)=0)=Finset.univ :=
    Finset.filter_true_of_mem (fun _ _ i ↦ Fin.elim0 i)
  have part := quadricZeroCentre_zeroFibre_rays Q (fun i ↦ Fin.elim0 i) φ
  rw [set,f0,zero_add] at part
  let block (γ : Point k 2) := ∑ a ∈ Finset.univ.filter (fun a : k ↦ a^2*eval γ.rep b=c₀), f (a • γ.rep)
  have radial (γ : Point k 2) : (∑ a ∈ Finset.univ.erase (0:k),φ (a • γ.rep))=block γ := by
    have omitZero := Finset.univ.sum_erase_add (fun a : k ↦ φ (a • γ.rep)) (Finset.mem_univ 0)
    rw [zero_smul,f0,add_zero] at omitZero
    rw [omitZero]
    simp only [block,Finset.sum_filter,φ,hom.eval_smul]
  have total : (∑ γ ∈ D,block γ)=(∑ γ ∈ A,block γ) := by
    refine Finset.sum_subset (fun γ _ ↦ all γ) (fun γ _ off ↦ ?_)
    have zeroVal : eval γ.rep b=0 := by simpa [D] using off
    simp [block,zeroVal,unit.symm]
  rw [Finset.sum_filter,←show (∑ z : Vec k 2,φ z)=∑ z : Vec k 2,if eval z b=c₀ then f z else 0 from rfl,part]
  exact (Finset.sum_congr rfl (fun γ _ ↦ radial γ)).trans total.symm

end

open scoped Classical in
/-- The actual binary sum at a fixed nonopposite ratio is a sum of
linear twists on the nonzero radial conics, for every rank-one form. -/
theorem quadricZeroCentre_rankOne_ratio_conics [Fintype k]
    (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (w₀ : Vec k N) (b : Poly k 2) (quad : b.IsHomogeneous 2) (repr : ∀ i, quadricZeroCentreRestriction B i=w₀ i • b)
    (d v : Vec k N) (p l : Vec k 3) (ψ : AddChar k ℂ) (u μ ρ : k) (unit : μ≠0) (n0 : ρ≠0) (n1 : ρ≠1)
    (out : v+u • quadricZeroCentreShift M B d p=(-u*μ) • w₀) :
    let h := Fin.append d p
    let w := Fin.append v l
    let D := ({γ : Point k 2 | eval γ.rep b≠0} : Set (Point k 2)).toFinite.toFinset
    (∑ z ∈ Finset.univ.filter (fun z : Vec k 2 ↦ (z,ρ)∈quadricZeroCentreSurface b μ),
      ψ (quadricZeroCentrePairPhase M B C d v p l u ρ z 0)) =
      ∑ γ ∈ D, let q := quadricZeroLineDirection N γ.rep
        ∑ a ∈ Finset.univ.filter (fun a : k ↦ a^2*eval γ.rep b=μ*ρ*(1-ρ)),
          ψ ((u*μ*eval q F/eval γ.rep b+dot w q+u*eval h (quadricZeroLineMixedPolynomial F q))*a-
            (dot w h+2*u*eval h F)*ρ+u*eval h F) := by
  classical
  intro h w D
  have nl := mul_ne_zero (mul_ne_zero unit n0) (sub_ne_zero.mpr n1.symm)
  simp only [quadricZeroCentreSurface,Set.mem_ofPred_eq,n0,n1,true_and,ne_eq,not_false_eq_true]
  rw [quadricZeroCentre_nonzeroLevel_rays b quad (μ*ρ*(1-ρ)) nl]
  apply Finset.sum_congr rfl
  intro γ hγ
  apply Finset.sum_congr rfl
  intro a ha
  exact congrArg ψ (quadricZeroCentre_rankOne_conic_phase F cubic M sym B hom C model w₀ b quad repr
    d v p l γ.rep u μ ρ a n0 n1 out (Finset.mem_filter.mp ha).2 ((Set.Finite.mem_toFinset _).mp hγ))

end DimensionGrowth
