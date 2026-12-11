/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilSevenAverage
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! For a regular seven-variable tangent pencil with off-axis rank at
least six, the original marked hyperplane at both endpoints and the
centre costs the same fifth scale as the three determinant tests. -/

public noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil
open ZeroCentre (regularMember)
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k]

/-- At most three translated degree-m determinants vanish on the
normal plane. The centre and the two translated endpoints are counted. -/
theorem threeDeterminants_card {m : ℕ} (P : Pencil k m) (reg : P.regular) (p : Vec k 2) (r : k) :
    (univ.filter (fun t : Vec k 2 ↦ ¬(regularMember P t ∧ rayEndpointPair P p r t))).card≤
      3*m*Fintype.card k := by
  let D := (pencilPolynomial P).det
  let T (z : Vec k 2) := affineTranslate z D
  have valT (x z : Vec k 2) : eval x (T z)=(P.matrix (x+z)).det :=
    (affineTranslate_eval ..).trans (SixRegular.memberDeterminant_eval ..)
  have nz (z : Vec k 2) : T z≠0 := by
    obtain ⟨u,unit⟩ := reg
    intro zero
    apply unit
    simpa only [zero,map_zero,sub_add_cancel] using (valT (u-z) z).symm
  let M := D*T (-(r • p))*T ((1-r) • p)
  have mon := (SixRegular.memberDeterminant_homogeneous P).totalDegree_le
  have dt (z : Vec k 2) : (T z).totalDegree≤ m := (affineTranslate_degree ..).le.trans mon
  have deg : M.totalDegree≤3*m := (totalDegree_mul ..).trans
    (Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add mon (dt _))) (dt _) |>.trans (by omega))
  have card := finiteFieldPolynomial_zeroCard (n:=1) M
    (mul_ne_zero (mul_ne_zero (SixRegular.memberDeterminant_nonzero P reg) (nz _)) (nz _))
  have eq : {x | eval x M=0}=(univ.filter (fun t : Vec k 2 ↦ ¬(regularMember P t ∧ rayEndpointPair P p r t)) : Set _) := by
    ext x
    simp [M,D,regularMember,rayEndpointPair,SixRegular.memberDeterminant_eval,valT,sub_eq_add_neg]
    tauto
  rw [eq,Set.ncard_coe_finset,pow_one] at card
  exact card.trans (Nat.mul_le_mul_right _ deg)

set_option maxHeartbeats 700000 in
/-- The off-axis scalar pair with the two actual hyperplane endpoint
deletions is bounded by C q^5 uniformly in the displacement and twist. -/
theorem sevenHyperplane_regularFixedPair : ∃ (C : ℝ) (p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],
    p₀<ringChar k → ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (F : Poly k (7+2)) (P : Pencil k 7),
    F.IsHomogeneous 3 → P.regular → (∀ t,regularMember P t → t 0≠0) →
    (∀ t : Vec k 2,t 0≠0 → 6≤(P.matrix t).rank) →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (h w : Vec k (7+2)) (a b : k), a+b≠0 →
    let S := {x : Vec k (7+2) | back (m:=7) x 0≠0}
    ‖phaseSum ψ {x | appendMask S h x ∧ back (m:=7) (x+(b/(a+b)) • h) 0≠0}
      (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)‖≤C*(residueSize k)^5 := by
  obtain ⟨C,p,pos,pair⟩ := sevenRegular_fixedPair
  refine ⟨C+21,max 3 p,by positivity,?_⟩
  intro k _ _ high ψ nt F P hom regular inside ranks model h w a b den S
  have hi : 3<ringChar k := (le_max_left ..).trans_lt high
  have nz (i : ℕ) (nz : 0 < i) (le : i≤3) : (i:k)≠0 := fun eq ↦
    (le.trans_lt hi).not_ge (Nat.le_of_dvd nz ((ringChar.spec k i).mp eq))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let r := b/(a+b)
  let f := w+((a+b)*r*(1-r)) • gradientAt F h
  let g (t : Vec k 2) := rayTangentSum ψ F t (a+b) 1 (front (n:=2) f) (back (m:=7) f)
  let d := back (m:=7) h
  let good (t : Vec k 2) := regularMember P t ∧ rayEndpointPair P d r t
  let keep (t : Vec k 2) := t 0≠0 ∧ (t-r • d) 0≠0 ∧ (t+(1-r) • d) 0≠0
  have incl {t} (ht : good t) : keep t := ⟨inside _ ht.1,inside _ ht.2.1,inside _ ht.2.2⟩
  let Q := residueSize k
  have one : 1≤Q := by
    change (1:ℝ)≤(Fintype.card k:ℝ)
    exact_mod_cast Fintype.card_pos (α:=k)
  have amp (t : Vec k 2) (hit : keep t) : ‖g t‖≤Q^4 := by
    have bd := rayTangent_norm_le ψ nt (by omega) P model t (by simpa using den : (a+b)*1≠0)
      (front (n:=2) f) (back (m:=7) f)
    have rk : (6:ℝ)≤(P.matrix t).rank := by exact_mod_cast ranks t hit.1
    exact bd.trans ((Real.rpow_le_rpow_of_exponent_le one (show (7:ℝ)-(P.matrix t).rank/2≤4 by linarith)).trans_eq
      (Real.rpow_natCast Q 4))
  have old := pair k (by omega) ψ nt F P hom regular model h w a b den
  dsimp only at old
  rw [regularCentre_fixedPair ψ hom P h w a b den,norm_mul,AddChar.norm_apply,one_mul] at old
  change ‖∑ t : Vec k 2,if good t then g t else 0‖≤C*Q^5 at old
  have err : ‖(∑ t : Vec k 2,if keep t then g t else 0)-∑ t : Vec k 2,if good t then g t else 0‖≤21*Q^5 := by
    rw [←sum_sub_distrib]
    calc
      _ ≤ ∑ t : Vec k 2,if ¬good t then Q^4 else 0 := by
        apply (norm_sum_le ..).trans (sum_le_sum _)
        intro t _
        by_cases ok : good t
        · simp [ok,incl ok]
        by_cases hk : keep t
        · simp [ok,hk,amp t hk]
        · simp [ok,hk];positivity
      _ = ((univ.filter (fun t : Vec k 2 ↦ ¬good t)).card:ℝ)*Q^4 := by rw [←sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ (21*Q)*Q^4 := mul_le_mul_of_nonneg_right (by
        change _≤(21:ℝ)*(Fintype.card k:ℝ)
        exact_mod_cast threeDeterminants_card P regular d r) (by positivity)
      _ = 21*Q^5 := by ring
  dsimp only [S]
  rw [normalCentre_fixedPair ψ hom (fun t ↦ t 0≠0) (fun t ↦ t 0≠0) h w a b den,
    norm_mul,AddChar.norm_apply,one_mul]
  have total : ‖∑ t : Vec k 2,if keep t then g t else 0‖≤(C+21)*Q^5 :=
    (norm_le_norm_sub_add _ (∑ t : Vec k 2,if good t then g t else 0)).trans
      ((add_le_add err old).trans_eq (by ring))
  apply (le_of_eq (congrArg norm (Finset.sum_congr rfl (fun t _ ↦ ?_)))).trans total
  by_cases hit : keep t
  · rw [ite_eq_left (show _ ∧ _ ∧ _ from hit),ite_eq_left hit]
  · rw [ite_eq_right (show ¬(_ ∧ _ ∧ _) from hit),ite_eq_right hit]

end DimensionGrowth.Pencil
