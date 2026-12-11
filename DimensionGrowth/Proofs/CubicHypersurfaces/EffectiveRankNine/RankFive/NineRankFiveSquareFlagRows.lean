/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareFlagFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareOriginal
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows

/-! The rank-five constant-y single-square branch of the quadric-span count in effective rank nine in an
arbitrary geometric flag. Its binary square recovers the ground span.
The geometric radical polar then gives the distinguished ground radical
quadratic without a choice of square root in the residue field. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def squareRadicalPolar {K : Type} [Field K] {n : ℕ} (G : Poly K n) (A H : Submodule K (Vec K n)) : Prop :=
  ∃ (u : Vec K n) (l : Vec K n →ₗ[K] K) (c : K),u∈A ∧ u≠0 ∧ H=l.ker ∧ c≠0 ∧ ∀ x,eval x (polar G u)=c*(l x)^2

private theorem rankFiveSquare_radicalGround {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H U : Submodule k (Vec k 9)}
    {A : Submodule (Alg k) (Vec (Alg k) 9)} (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) 5)
    (width : finrank k U=6) (pure : squareRadicalPolar (geometric F) A (baseSpace H))
    (E : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3)) (M : Mat k 6) (rank : M.rank=5) (B : Fin 6 → Poly k 3)
    (span : ∀ v,v∈U ↔ (E v).2=0) (hyper : ∀ v,v∈H ↔ (E v).2 0=0)
    (output : ∀ x t,eval (E.symm (0,t)) (polar F (E.symm (x,0)))=x ⬝ᵥ quadricZeroCentreOutputs B t)
    (kill : ∀ a,M*ᵥa=0 → ∀ v∈U,hessian F (E.symm (a,0))*ᵥv=0) :
    ∃ (a : M.mulVecLin.ker),a≠0 ∧ ∃ (γ : k),γ≠0 ∧ ∀ t : Vec k 3,a.val ⬝ᵥ quadricZeroCentreOutputs B t=γ*(t 0)^2 := by
  classical
  let η := algebraMap k (Alg k)
  let lift := extendVec (n:=9) η
  have hk := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rank,finrank_fin_fun] at hk
  let a := (finBasisOfFinrankEq k M.mulVecLin.ker (show finrank k M.mulVecLin.ker=1 by omega)) 0
  have na : a≠0 := Basis.ne_zero _ _
  let d := E.symm (a.val,0)
  let p := E.symm (0,![1,0,0])
  have outside : p∉H := by rw [hyper];simp [p]
  have off : lift p∉baseSpace H := fun m ↦ outside
    (show p∈H from (show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) ▸ (show p∈planeFieldPoints k (baseSpace H) from m))
  have dg : lift d∈A := groundHessian_mem_radical hom flag ((span d).mpr (by simp [d])) (kill a.val a.property)
  have nd : lift d≠0 := by
    intro hz
    have zero : d=0 := funext fun i ↦ η.injective ((congrFun hz i).trans η.map_zero.symm)
    have z := congrArg E zero
    rw [show d=_ from rfl,E.apply_symm_apply,map_zero] at z
    exact na (Subtype.ext (congrArg Prod.fst z))
  obtain ⟨u,l,c,ua,nu,hl,nc,square⟩ := pure
  obtain ⟨_,_,_,_,_,_,_,_,_,_,dim⟩ := flag
  rw [baseSpace_finrank,width] at dim
  have one : finrank (Alg k) A=1 := by omega
  have nu' : (⟨u,ua⟩ : A)≠0 := fun h ↦ nu (congrArg Subtype.val h)
  obtain ⟨s,hs⟩ := exists_smul_eq_of_finrank_eq_one one nu' (⟨lift d,dg⟩ : A)
  have scaled : s • u=lift d := congrArg Subtype.val hs
  have ns : s≠0 := by rintro rfl;exact nd (scaled.symm.trans (zero_smul ..))
  have read (v) : η (eval v (polar F d))=s*c*(l (lift v))^2 := by
    rw [evalPolar_extension η F v d]
    change eval (lift v) (polar (geometric F) (lift d))=_
    rw [←scaled,eval_polar_eq_dot_gradient,show dot (s • u) (gradientAt (geometric F) (lift v))=s*dot u (gradientAt (geometric F) (lift v)) from smul_dotProduct ..,
      ←eval_polar_eq_dot_gradient,square]
    ring
  have np : l (lift p)≠0 := fun h ↦ off (hl ▸ (show lift p∈l.ker from h))
  let γ := eval p (polar F d)
  have ng : γ≠0 := fun h ↦ (mul_ne_zero (mul_ne_zero ns nc) (pow_ne_zero 2 np)) ((read p).symm.trans ((congrArg η h).trans η.map_zero))
  refine ⟨a,na,γ,ng,fun t ↦ ?_⟩
  let z := E.symm (0,t)
  have zh : z-(t 0) • p∈H := by rw [hyper];simp [z,p];exact sub_self (t 0)
  have liftH : lift (z-(t 0) • p)∈baseSpace H := Submodule.subset_span ⟨_,zh,rfl⟩
  have image : lift (z-(t 0) • p)=lift z-(η (t 0)) • lift p := by
    funext i;exact (η.map_sub _ _).trans (congrArg (fun u ↦ η (z i)-u) (η.map_mul _ _))
  rw [image,hl,LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at liftH
  rw [←output]
  apply η.injective
  change η (eval z (polar F d))=η (γ*(t 0)^2)
  rw [read,map_mul,map_pow,show η γ=_ from read p,liftH]
  ring

theorem nineRankFive_squareFlag_regularRows (projection : Claim.projectScalarStrata) :
    ∃ (A₀ : ℝ) (b p₀ : ℕ),0≤A₀ ∧ ∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → singularCodim F 3 → ∀ (H : Submodule k (Vec k 9)) (A S : Submodule (Alg k) (Vec (Alg k) 9)),
      normalFlag (geometric F) A S (baseSpace H) 5 → finrank (Alg k) S+3=9 →
      nonzeroSquareOutput (geometric F) S (baseSpace H) → squareRadicalPolar (geometric F) A (baseSpace H) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | x∉H} (fun h x s r ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∉H) (front z) (back z)) A₀ b := by
  obtain ⟨K,b,p,nn,rows⟩ := nineRankFive_squareOriginal_regularRows projection
  refine ⟨K,b,p,nn,?_⟩
  intro k _ _ _ _ _ _ _ char F hom cod H A S flag width sq pure ψ nt
  obtain ⟨U,D,desc,ground,one⟩ := squareOutput_ground_of_geometric hom cod flag width sq
  have six : finrank k U=6 := by rw [←baseSpace_finrank U,desc];omega
  obtain ⟨E,M,B,c,e,sym,rank,bh,span,hyper,model,bound,output,kill⟩ := normalFlag_singleSquareBlock hom ground six one
  obtain ⟨a,na,γ,ng,radical⟩ := rankFiveSquare_radicalGround hom (desc ▸ flag) six pure E M rank B span hyper output kill
  exact rows k char F hom cod H E hyper M sym rank B bh c model e bound a na γ ng radical ψ nt

end DimensionGrowth
