/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicCubicCentres
public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariatePolynomialWeil
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicPhase
import Mathlib.Tactic.ComputeDegree

/-! On a marked affine line a compatible quadratic tangent frequency
has a quadratic lift. Completion gives an explicit quartic whose two
lowest nonconstant coefficients test the physical twists. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] {N : ℕ}

def quadricAxialMixed (B : Fin N → Poly k 3) (t u : Vec k 3) : Vec k N :=
  fun i ↦ ((quadricHessian k 3 (B i))*ᵥu) ⬝ᵥ t

def quadricAxialLinear (M : Mat k N) (c : Poly k 3) (σ : k) (l t u : Vec k 3) (h w : Vec k N) : k :=
  σ*eval t (polar c u)+dot l u-(w ⬝ᵥ (M*ᵥh)+h ⬝ᵥ (M*ᵥw))/(4*(σ*t 0))

def quadricAxialQuadratic (M : Mat k N) (c : Poly k 3) (σ : k) (t u : Vec k 3) (h w z : Vec k N) : k :=
  σ*eval u (polar c t)-(quad M w+z ⬝ᵥ (M*ᵥh)+h ⬝ᵥ (M*ᵥz))/(4*(σ*t 0))

theorem quadricConic_axialPhase [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (large : 3<ringChar k) (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun p ↦ eval p c) x t)
    (σ : k) (ns : σ≠0) (v : Vec k N) (l t u : Vec k 3) (nt₀ : t 0≠0) (yu : u 0=0)
    (h w z : Vec k N) (hh : M*ᵥh=v+σ • quadricZeroCentreOutputs B t)
    (hw : M*ᵥw=σ • quadricAxialMixed B t u) (hz : M*ᵥz=σ • quadricZeroCentreOutputs B u)
    (ψ : AddChar k ℂ) (nt : ψ≠1) :
    ∃ P : Polynomial k,P.natDegree≤4 ∧
      P.coeff 1=quadricAxialLinear M c σ l t u h w ∧ P.coeff 2=quadricAxialQuadratic M c σ t u h w z ∧
      P.coeff 4= -quad M z/(4*(σ*t 0)) ∧
      ‖∑ a : k,quadricCentredRay F ψ σ v l (t+a • u)‖=‖∑ a : k,ψ (P.eval a)‖*residueSize k^((N:ℝ)-M.rank/2) := by
  let scale₀ := σ*t 0
  have ns₀ : scale₀≠0 := mul_ne_zero ns nt₀
  let A := -quad M z/(4*scale₀)
  let D := σ*eval u c-(w ⬝ᵥ (M*ᵥz)+z ⬝ᵥ (M*ᵥw))/(4*scale₀)
  let E := quadricAxialQuadratic M c σ t u h w z
  let J := quadricAxialLinear M c σ l t u h w
  let K := σ*eval t c+dot l t-quad M h/(4*scale₀)
  let P : Polynomial k := Polynomial.C A*Polynomial.X^4+Polynomial.C D*Polynomial.X^3+
    Polynomial.C E*Polynomial.X^2+Polynomial.C J*Polynomial.X+Polynomial.C K
  refine ⟨P,by dsimp only [P];compute_degree,?_,?_,?_,?_⟩
  · change P.coeff 1=J
    simp [P]
  · change P.coeff 2=E
    simp [P]
  · change P.coeff 4=A
    simp [P]
  let G := (quadraticChar k scale₀:ℂ)^M.rank*∑ x : Vec k N,ψ (quad M x)
  let f (a : k) := quadricCentredRay F ψ σ v l (t+a • u)
  let phase (a : k) := quadricCentrePhase M B (fun p ↦ eval p c) 0 v (t+a • u) 0 l σ 0
  have read (a : k) : (∑ x : Vec k N,ψ (phase a x))=f a := by
    simp only [phase,f,quadricCentredRay,quadricCentrePhase,zero_mul,add_zero,model]
  have coeff (a : k) : quadricCentreCoefficient (t+a • u) 0 σ 0=scale₀ := by simp [quadricCentreCoefficient,scale₀,yu]
  have lift (a : k) : M*ᵥ(h+a • w+a^2 • z)=quadricCentreFrequency M B 0 v (t+a • u) 0 σ 0 := by
    simp only [mulVec_add,mulVec_smul,hh,hw,hz,quadricCentreFrequency,zero_smul,add_zero,mulVec_zero,smul_zero]
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,quadricZeroCentreOutputs,quadricAxialMixed,
      quadric_normalIncrement (bh i),mulVec_smul,smul_dotProduct,(bh i).eval_smul]
    ring
  have val (a : k) : f a=ψ (P.eval a)*G := by
    have stat := quadricRegularCentre_stationaryPhase ψ nt (by omega) M sym B (fun p ↦ eval p c) 0 v _ 0 l σ 0
      ((coeff a).trans_ne ns₀) (h+a • w+a^2 • z) (lift a)
    dsimp only at stat
    rw [coeff] at stat
    rw [←read,show (∑ x : Vec k N,ψ (phase a x))=_ from stat]
    apply congrArg (fun p : k ↦ ψ p*G)
    have scale : polar c (a • u)=a • polar c u := (Fintype.linearCombination k (fun i ↦ pderiv i c)).map_smul a u
    simp only [quadricCentrePhase,quadricZeroCentreModel,quad,zero_dotProduct,zero_mul,dotProduct_zero,add_zero,
      cubicResidue_addPolars ch,ch.eval_smul,scale,smul_eq_C_mul,map_mul,eval_C,(cubicPolar_homogeneous ch t).eval_smul,
      A,D,E,J,K,scale₀,quadricAxialLinear,quadricAxialQuadratic,P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,show ∀ p q : Vec k 3,dot p q=p ⬝ᵥ q from fun _ _ ↦ rfl,
      show ∀ p q : Vec k N,dot p q=p ⬝ᵥ q from fun _ _ ↦ rfl,
      mulVec_add,mulVec_smul,dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul]
    ring
  have norm := (quadricRegularCentre_tangentSum ψ nt (by omega) M sym B (fun p ↦ eval p c) 0 v (t+(0:k) • u) 0 l σ 0 ((coeff 0).trans_ne ns₀)).2 ⟨_,lift 0⟩
  change ‖∑ x : Vec k N,ψ (phase 0 x)‖=_ at norm
  rw [read,val,norm_mul,AddChar.norm_apply,one_mul] at norm
  change ‖∑ a : k,f a‖=_
  simp_rw [val]
  rw [←sum_mul,norm_mul,norm]

end DimensionGrowth
