/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreNormalChange
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The two cubic evaluations at a common binary zero line, after
centring both tangential and normal endpoint coordinates. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n N : ℕ}

private theorem zeroLine_cubicCoefficients (F : Poly k n) (hom : F.IsHomogeneous 3) (g h : Vec k n) :
    ∃ c d : k, ∀ a b : k, eval (a • g+b • h) F =
      a^3*eval g F+a^2*b*c+a*b^2*d+b^3*eval h F := by
  let J := Fintype.linearCombination k ![g,h]
  have image (a b : k) : J ![a,b] = a • g+b • h := by
    simp [J,Fintype.linearCombination_apply,Fin.sum_univ_two]
  obtain ⟨P,_,pol,_⟩ := binaryForm_univariate _ (homogeneous_linearPullback J hom)
  have evalP (a b : k) :
      eval (a • g+b • h) F = P.coeff 3*a^3+P.coeff 2*a^2*b+P.coeff 1*a*b^2+P.coeff 0*b^3 := by
    rw [←image,←eval_linearPullback,←pol]
    simp [Polynomial.homogenize,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      eval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two]
    ring
  have gval : eval g F = P.coeff 3 := by simpa using evalP 1 0
  have hval : eval h F = P.coeff 0 := by simpa using evalP 0 1
  refine ⟨P.coeff 2,P.coeff 1,fun a b ↦ ?_⟩
  rw [evalP,gval,hval]
  ring

private theorem zeroLine_pairPhase_from_expansion (F : Poly k n) (g h : Vec k n) (c d : k)
    (expand : ∀ a b : k, eval (a • g+b • h) F = a^3*eval g F+a^2*b*c+a*b^2*d+b^3*eval h F) :
    ∀ (w : Vec k n) (U ρ x : k), ρ ≠ 0 → ρ ≠ 1 →
      (U/ρ)*eval (x • g-ρ • h) F +(U/(1-ρ))*eval (x • g+(1-ρ) • h) F + dot w (x • g-ρ • h) =
      ((U*eval g F)/(ρ*(1-ρ)))*x^3 + (dot w g+U*d)*x -
        (dot w h+2*U*eval h F)*ρ+U*eval h F := by
  intro w U ρ x n0 n1
  have linear : dot w (x • g-ρ • h) = x*dot w g-ρ*dot w h := by
    change w ⬝ᵥ (x • g-ρ • h) = _
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul]
    rfl
  rw [linear]
  rw [sub_eq_add_neg,←neg_smul,expand,expand]
  field_simp [sub_ne_zero.mpr n1.symm]
  ring

/-- On the line with direction g the cubic scale term has coefficient
U F(g), and the two remaining twists are explicitly affine in the
normal frequency. The mixed cubic coefficient is independent of the
ratio, the scale on the line, the normalization U and the frequency. -/
theorem quadricZeroLine_original_pairPhase (F : Poly k n) (hom : F.IsHomogeneous 3) (g h : Vec k n) :
    ∃ d : k, ∀ (w : Vec k n) (U ρ x : k), ρ ≠ 0 → ρ ≠ 1 →
      (U/ρ)*eval (x • g-ρ • h) F +(U/(1-ρ))*eval (x • g+(1-ρ) • h) F + dot w (x • g-ρ • h) =
      ((U*eval g F)/(ρ*(1-ρ)))*x^3 + (dot w g+U*d)*x -
        (dot w h+2*U*eval h F)*ρ+U*eval h F := by
  obtain ⟨c,d,expand⟩ := zeroLine_cubicCoefficients F hom g h
  exact ⟨d,zeroLine_pairPhase_from_expansion F g h c d expand⟩

/-- The coefficient of the tangent line variable times the square of
the displacement is a polynomial in the original displacement. -/
def quadricZeroLineMixedPolynomial (F : Poly k n) (g : Vec k n) : Poly k n :=
  C (2:k)⁻¹*(affineTranslate g F-affineTranslate (-g) F)-C (eval g F)

theorem quadricZeroLine_mixed_degree (F : Poly k n) (hom : F.IsHomogeneous 3) (g : Vec k n) :
    (quadricZeroLineMixedPolynomial F g).totalDegree ≤ 3 := by
  have deg (v : Vec k n) : (affineTranslate v F).totalDegree ≤ 3 := by
    apply (totalDegree_aeval_le (D:=1) F (fun i _ ↦ (totalDegree_add ..).trans
      (max_le (TauCeti.totalDegree_X_le _) (by simp)))).trans
    simpa only [mul_one] using hom.totalDegree_le
  unfold quadricZeroLineMixedPolynomial
  exact (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (by
    rw [totalDegree_C,zero_add]; exact (totalDegree_sub ..).trans (max_le (deg g) (deg (-g))))) (by simp))

theorem quadricZeroLine_original_pairPhase_explicit [NeZero (2:k)]
    (F : Poly k n) (hom : F.IsHomogeneous 3) (g h : Vec k n) :
    ∀ (w : Vec k n) (U ρ x : k), ρ ≠ 0 → ρ ≠ 1 →
      (U/ρ)*eval (x • g-ρ • h) F +(U/(1-ρ))*eval (x • g+(1-ρ) • h) F + dot w (x • g-ρ • h) =
      ((U*eval g F)/(ρ*(1-ρ)))*x^3 + (dot w g+U*eval h (quadricZeroLineMixedPolynomial F g))*x -
        (dot w h+2*U*eval h F)*ρ+U*eval h F := by
  obtain ⟨c,d,expand⟩ := zeroLine_cubicCoefficients F hom g h
  have plus := expand 1 1
  have minus := expand (-1) 1
  simp only [one_smul,neg_smul,one_pow,one_mul,mul_one,neg_one_sq,neg_one_mul] at plus minus
  have id : eval h (quadricZeroLineMixedPolynomial F g)=d := by
    simp only [quadricZeroLineMixedPolynomial,map_sub,map_mul,eval_C,affineTranslate_eval]
    rw [add_comm h g,add_comm h (-g)]
    field_simp [NeZero.ne (2:k)]
    linear_combination plus-minus
  rw [id]
  exact zeroLine_pairPhase_from_expansion F g h c d expand

/-- Tangential orthogonality allows evaluation at x=-rho*d on the
zero-output fibre. This realizes exactly the centred endpoints used by
the homogeneous cubic identity. -/
theorem quadricZeroLine_phase_at_centre [NeZero (2:k)] (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2) (C : Vec k 3 → k)
    (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (d v : Vec k N) (p l : Vec k 3) (g : Vec k 2) (U ρ x : k) (n0 : ρ ≠ 0) (n1 : ρ ≠ 1)
    (compat : v+U • quadricZeroCentreShift M B d p=0)
    (root : (fun i ↦ eval (x • g) (quadricZeroCentreRestriction B i))=0) :
    let h := Fin.append d p
    let w := Fin.append v l
    let q := Fin.append (0 : Vec k N) (flagTailLift g)
    quadricZeroCentrePairPhase M B C d v p l U ρ (x • g) 0 =
      (U/ρ)*eval (x • q-ρ • h) F+(U/(1-ρ))*eval (x • q+(1-ρ) • h) F+dot w (x • q-ρ • h) := by
  intro h w q
  let X := -ρ • d
  let t := flagTailLift (x • g) - ρ • p
  have constant := quadricZeroCentre_pairPhase_linear M sym B hom C d v p l U ρ n0 n1 (x • g) X
  rw [compat,root,smul_zero,add_zero,show dot (0:Vec k N) X=0 from zero_dotProduct _,zero_add] at constant
  rw [←constant]
  have first : x • q-ρ • h=Fin.append X t := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [h,q,X,-Fin.natAdd_eq_addNat]
    | right j => simp [h,q,t,map_smul,-Fin.natAdd_eq_addNat]
  have second : x • q+(1-ρ) • h=Fin.append (X+d) (t+p) := by
    rw [sub_smul,one_smul,←show x • q-ρ • h+h=x • q+(h-ρ • h) from by abel,first]
    funext i
    cases i using Fin.addCases <;> simp [h,-Fin.natAdd_eq_addNat]
  rw [first,second,model,model]
  change _+dot v X+dot l t=_+dot (Fin.append v l) (Fin.append X t)
  rw [show dot (Fin.append v l) (Fin.append X t)=dot v X+dot l t from by
    simp [dot,Fin.sum_univ_add,-Fin.natAdd_eq_addNat],add_assoc]

end DimensionGrowth
