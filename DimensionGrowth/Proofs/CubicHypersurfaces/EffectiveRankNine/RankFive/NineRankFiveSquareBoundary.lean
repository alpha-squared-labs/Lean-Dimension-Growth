/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareBoundaryCoefficients
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareBoundaryCoefficients
public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariatePolynomialWeil

/-! The square output on a constant normal plane in the quadric-span count in effective rank nine, rank five.
The original singular-codimension hypothesis forces a cubic or a generically
quadratic phase along its last normal coordinate. -/

public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open NineRegular
variable {k : Type} [Field k] [Fintype k]

theorem rankFiveSquare_boundaryLeading {F : Poly k 9} (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    (size : 3≤Fintype.card k) (e : Vec k 6) (c : Poly k 3) (hc : c.IsHomogeneous 3)
    (boundary : ∀ (x : Vec k 6) (z w : k),eval (Fin.append x ![0,z,w]) F=z^2*dot e x+eval ![0,z,w] c) :
    squareW3 c≠0 ∨ squareLinearZ c≠0 := by
  by_contra! van
  obtain ⟨a,b,fac⟩ := NineRegular.binaryBoundaryFactor hc van.1 van.2
  let E := (dotProductEquiv k (Fin 6) e).comp (LinearMap.funLeft k k (Fin.castAdd 3))
  let l : Vec k 9 →ₗ[k] k := E+a • LinearMap.proj 7+b • LinearMap.proj 8
  apply NineRegular.noCoordinateDoubleFactor hom cod size 6 7 (functionalPolynomial l) (functionalPolynomial_hom _)
  intro v hv
  let x := front (m:=6) (n:=3) v
  have coords : back (m:=6) (n:=3) v=![0,v 7,v 8] := by
    funext i;fin_cases i
    · exact hv
    · rfl
    · rfl
  have eq := boundary x (v 7) (v 8)
  rw [←coords,show Fin.append x (back (m:=6) (n:=3) v)=v from Fin.append_castAdd_natAdd,coords,fac] at eq
  rw [eq,eval_functionalPolynomial]
  change (v 7)^2*dot e x+(v 7)^2*(a*v 7+b*v 8)=(v 7)^2*(dot e x+a*v 7+b*v 8)
  ring

theorem squareBoundary_normalLineBudget (c : Poly k 3) (hc : c.IsHomogeneous 3)
    (leading : squareW3 c≠0 ∨ squareLinearZ c≠0) (char : 3<ringChar k) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (σ : k) (ns : σ≠0) (l : Vec k 3) (y : k) :
    ∑ z : k,‖∑ w : k,ψ (σ*eval ![y,z,w] c+dot l ![y,z,w])‖≤3*residueSize k^(3/2:ℝ) := by
  let q := residueSize k
  let T (z : k) := ∑ w : k,ψ (σ*eval ![y,z,w] c+dot l ![y,z,w])
  let A := σ*squareW3 c
  let B (z : k) := σ*squareWLinear c ![y,z]
  let P (z : k) : Polynomial k := Polynomial.C A*Polynomial.X^3+Polynomial.C (B z)*Polynomial.X^2+
    Polynomial.C (σ*squareWQuadratic c ![y,z]+l 2)*Polynomial.X+Polynomial.C (σ*eval ![y,z,0] c+l 0*y+l 1*z)
  have snoc (z w : k) : Fin.snoc (α:=fun _ : Fin 3 ↦ k) ![y,z] w=![y,z,w] := by
    funext i;fin_cases i <;> simp [Fin.snoc]
  have value (z w : k) : (P z).eval w=σ*eval ![y,z,w] c+dot l ![y,z,w] := by
    have h := squareMomentCubic_decompose c hc ![y,z] w
    rw [snoc,snoc] at h
    simp only [P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,h]
    simp [A,B,dot,Fin.sum_univ_succ]
    ring
  let bad := univ.filter fun z : k ↦ A=0 ∧ B z=0
  have count : bad.card≤1 := by
    apply card_le_one.mpr
    intro z hz w hw
    have a := (mem_filter.mp hz).2
    have b := (mem_filter.mp hw).2
    have nz := leading.resolve_left (fun nc ↦ mul_ne_zero ns nc a.1)
    exact squareWLinear_injectiveZ c nz y (mul_left_cancel₀ ns (a.2.trans b.2.symm))
  have tame (z : k) (good : z∉bad) : ‖T z‖≤2*Real.sqrt q := by
    have nz (d : ℕ) (pos : 0<d) (le : d≤3) : (d:k)≠0 := fun eq ↦
      (le.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k d).mp eq))
    have deg : (P z).natDegree=3 ∨ (P z).natDegree=2 := by
      by_cases a : A=0
      · have b : B z≠0 := fun dead ↦ good (mem_filter.mpr ⟨mem_univ _,a,dead⟩)
        exact Or.inr (by simpa only [P,a,map_zero,zero_mul,zero_add] using
          (Polynomial.natDegree_quadratic (b:=σ*squareWQuadratic c ![y,z]+l 2)
            (c:=σ*eval ![y,z,0] c+l 0*y+l 1*z) b))
      · exact Or.inl (Polynomial.natDegree_cubic a)
    have size : (P z).natDegree≤3 := deg.elim (·.le) (fun h ↦ h.le.trans (by decide))
    have bound := polynomialPhase_weilBound ψ nt (P z) (nz _ (deg.elim (fun h ↦ by omega) (fun h ↦ by omega)) size)
    simp_rw [value] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show (P z).natDegree-1≤2 by omega))
      (Real.sqrt_nonneg _))
  have trivial (z : k) : ‖T z‖≤q := (norm_sum_le ..).trans (by simp [AddChar.norm_apply,q,residueSize])
  have one : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have qp : 0<q := zero_lt_one.trans_le one
  change ∑ z : k,‖T z‖≤3*q^(3/2:ℝ)
  calc
    _ ≤ ∑ z : k, ((if z∈bad then q else 0)+2*Real.sqrt q) := sum_le_sum (fun z _ ↦ by
      by_cases h : z∈bad
      · simp only [ite_eq_left h];exact (trivial z).trans (le_add_of_nonneg_right (by positivity))
      · simpa only [ite_eq_right h,zero_add] using tame z h)
    _ = bad.card*q+q*(2*Real.sqrt q) := by
      rw [sum_add_distrib,←sum_filter,sum_const,sum_const,filter_mem_eq_inter,univ_inter,
        card_univ,nsmul_eq_mul,nsmul_eq_mul]; rfl
    _ ≤ q+q*(2*Real.sqrt q) := add_le_add (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (by exact_mod_cast count : (bad.card:ℝ)≤1) qp.le) le_rfl
    _ ≤ 3*q^(3/2:ℝ) := by
      rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add qp,Real.rpow_one,←Real.sqrt_eq_rpow]
      nlinarith only [mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr one) qp.le]

end DimensionGrowth
