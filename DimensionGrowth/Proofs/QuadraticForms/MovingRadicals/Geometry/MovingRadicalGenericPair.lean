/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalScalarIncidence
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
import all DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericCentre
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayUniformBounds
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayGridSupport

/-! A nonzero summand of the two-scalar transform forces membership in the
column incidence on the geometric grid, before projecting either scalar. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k] [Fintype k] {N r : ℕ}

@[expose] def genericPairTerm (ψ : AddChar k ℂ) (F : Poly k (N+2)) (mask keep : Vec k 2 → Prop)
    (h w : Vec k (N+2)) (a : Vec k 2) : ℂ :=
  let S := {x | mask (back (m:=N) (n:=2) x)}
  if a 0*a 1*(a 0+a 1)≠0 then
    phaseSum ψ {x | appendMask S h x ∧ keep (back (x+(a 1/(a 0+a 1)) • h))}
      (fun x ↦ a 0*eval x F+a 1*eval (x+h) F+dot w x)
  else 0

theorem genericPart_eq_average (ψ : AddChar k ℂ) (F : Poly k (N+2)) (mask keep : Vec k 2 → Prop)
    (h w : Vec k (N+2)) : genericPart ψ F mask keep h w=scalarPlaneAverage (genericPairTerm ψ F mask keep h w) := by
  unfold genericPart scalarPiece scalarPlaneAverage
  rw [←(finTwoArrowEquiv k).symm.sum_comp,Fintype.sum_prod_type]
  apply congrArg (_*·)
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  by_cases yes : a*b*(a+b)≠0 <;> simp [genericPairTerm,finTwoArrowEquiv,yes,phaseSum]

variable [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (mask keep : Vec k 2 → Prop) (rank : ∀ t,keep t → (P.matrix t).rank=r)

include nt odd hom model rank in
theorem genericPairTerm_bound (D : ℝ) (nonneg : 0≤D)
    (cap : ∀ σ : k,σ≠0 → ∀ v : Vec k N,((commonCentres P keep σ v).card:ℝ)≤D)
    (h w : Vec k (N+2)) (a : Vec k 2) :
    ‖genericPairTerm ψ F mask keep h w a‖≤D*residueSize k^((N:ℝ)-r/2) := by
  by_cases live : a 0*a 1*(a 0+a 1)≠0
  swap
  · simp only [genericPairTerm,live,ite_false,norm_zero]
    exact mul_nonneg nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have den := (mul_ne_zero_iff.mp live).2
  rw [genericPairTerm,ite_eq_left live,normalCentre_fixedPair ψ hom mask keep h w _ _ den,norm_mul,AddChar.norm_apply,one_mul]
  exact (tangentPlane ψ nt odd P model keep rank den _ _ _ _).trans
    (mul_le_mul_of_nonneg_right (cap _ den _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

include nt odd hom model rank in
theorem genericPairTerm_support (I : Fin r ↪ Fin N) (minor : ∀ t,keep t → ((P.matrix t).submatrix I I).det≠0)
    (h w : Vec k (N+2)) (a : Vec k 2) (live : genericPairTerm ψ F mask keep h w a≠0) :
    a∈columnScalarFibre P I F (Fin.append h w) := by
  let σ := a 0+a 1
  let ρ := a 1/σ
  let u := σ*ρ*(1-ρ)
  let f := w+u • gradientAt F h
  have yes : a 0*a 1*σ≠0 := by
    intro no
    apply live
    rw [genericPairTerm,ite_eq_right (not_not.mpr no)]
  have den := (mul_ne_zero_iff.mp yes).2
  rw [genericPairTerm,ite_eq_left yes,normalCentre_fixedPair ψ hom mask keep h w _ _ den] at live
  have point : ∃ t,keep t ∧ rayTangentSum ψ F t σ 1 (front (n:=2) f) (back (m:=N) f)≠0 := by
    by_contra! none
    apply live
    rw [Finset.sum_eq_zero (fun t _ ↦ ?_),mul_zero]
    split_ifs with test
    · exact none t test.1
    · rfl
  obtain ⟨t,on,nz⟩ := point
  let b := fun i ↦ eval t (P.b i)
  have comp := rayTangent_compatible ψ nt odd P model t σ 1 (front (n:=2) f) (back (m:=N) f) nz
  rw [one_pow,mul_one,←map_smul,←map_add] at comp
  have mem := (radicalRestriction_zero_iff (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _)) _).mp comp
  rw [←principalColumnRange _ I (rank t on) (minor t on)] at mem
  obtain ⟨y,hy⟩ := mem
  change (P.matrix t).submatrix id I *ᵥ y=σ • b+front (n:=2) f at hy
  refine ⟨den,t,σ • y,?_⟩
  rw [show back (m:=N+2) (Fin.append h w)=w from funext (Fin.append_right h w),
    show front (n:=N+2) (Fin.append h w)=h from funext (Fin.append_left h w)]
  have product : σ*u=a 0*a 1 := by
    dsimp only [u,ρ,σ] at den ⊢
    field_simp
    ring
  rw [frequencyColumn,mulVec_smul,hy]
  change σ • front (n:=2) w+(a 0*a 1) • front (n:=2) (gradientAt F h)=
    σ • (σ • b+(front (n:=2) w+u • front (n:=2) (gradientAt F h)))-σ^2 • b
  rw [smul_add,smul_add,smul_smul,smul_smul,product,pow_two]
  abel

omit [Fintype k] [NeZero (2:k)] [NeZero (3:k)] in
theorem columnScalarFibre_map (I : Fin r ↪ Fin N) (F : Poly k (N+2)) (P : Pencil k N)
    (z : Vec k ((N+2)+(N+2))) (a : Vec k 2) (on : a∈columnScalarFibre P I F z) :
    geomGrid (columnScalarFibre (P.mapCoefficients (algebraMap k (Alg k))) I (geometric F)
      (extendVec (algebraMap k (Alg k)) z)) a := by
  let ι := algebraMap k (Alg k)
  let h := front (n:=N+2) z
  let w := back (m:=N+2) z
  let σ := a 0+a 1
  have grad : gradientAt (geometric F) (extendVec ι h)=extendVec ι (gradientAt F h) := by
    funext i
    change eval (extendVec ι h) (pderiv i (MvPolynomial.map ι F))=ι (eval h (pderiv i F))
    rw [pderiv_map,MvPolynomial.map_eval];rfl
  obtain ⟨den,t,y,freq⟩ := on
  refine ⟨by change ι (a 0)+ι (a 1)≠0;rw [←map_add];exact (map_ne_zero ι).mpr den,extendVec ι t,extendVec ι y,?_⟩
  change (ι (a 0)+ι (a 1)) • front (n:=2) (extendVec ι w)+(ι (a 0)*ι (a 1)) • front (n:=2) (gradientAt (geometric F) (extendVec ι h))=
    frequencyColumn (P.mapCoefficients ι) I (extendVec ι t) (extendVec ι y) ((ι (a 0)+ι (a 1))^2)
  rw [grad,frequencyColumn,matrix_map_direction]
  have read (i) : eval (extendVec ι t) ((P.mapCoefficients ι).b i)=ι (eval t (P.b i)) := by
    change eval (extendVec ι t) (MvPolynomial.map ι (P.b i))=_
    rw [MvPolynomial.map_eval];rfl
  funext i
  have val := congrArg ι (congrFun freq i)
  change ι (σ*w (i.castAdd 2)+a 0*a 1*gradientAt F h (i.castAdd 2))=
    ι (((P.matrix t).submatrix id I *ᵥ y) i-σ^2*eval t (P.b i)) at val
  rw [map_add,map_mul,map_mul,map_mul,map_sub,map_mul,map_pow,ι.map_mulVec] at val
  simpa only [σ,map_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,read,front,extendVec,Matrix.mulVec,dotProduct,Matrix.map,Matrix.submatrix,Matrix.of_apply,Function.comp_apply] using val

end DimensionGrowth.MovingRadical
