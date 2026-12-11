/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryCriticalPhase
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeRayCharts

/-! A stationary twist along a fixed differential kernel leaves two
free ternary frequency coordinates. The resulting charts have degree two. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] [Fintype k] (M : SixPolarBinaryModel k)

omit [Fintype k] in
private theorem twistPlane (u : Vec k 3) (nu : u≠0) :
    ∃ (T : Vec k 2 →ₗ[k] Vec k 3) (e : Vec k 3),∀ (l : Vec k 3) (a : k),
      dot l u+a=0 → ∃ s,T s-a • e=l := by
  let φ := dotProductEquiv k (Fin 3) u
  have nz : φ≠0 := (dotProductEquiv k _).map_ne_zero_iff.mpr nu
  have dim : finrank k φ.ker+1=3 := by simpa only [finrank_fin_fun] using φ.finrank_ker_add_one_of_ne_zero nz
  let f : Vec k 2 ≃ₗ[k] φ.ker := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun];omega)
  obtain ⟨i,ni⟩ := Function.ne_iff.mp nu
  change u i≠0 at ni
  let e := (u i)⁻¹ • Pi.single i (1:k)
  have one : φ e=1 := by
    change u ⬝ᵥ ((u i)⁻¹ • Pi.single i 1)=1
    simp [dotProduct_smul,ni]
  refine ⟨φ.ker.subtype.comp f.toLinearMap,e,fun l a eq ↦ ?_⟩
  have eq' : φ l+a=0 := by
    change u ⬝ᵥ l+a=0
    rwa [dotProduct_comm u l]
  have mem : l+a • e ∈ φ.ker := by
    rw [LinearMap.mem_ker,map_add,map_smul,one,smul_eq_mul,mul_one]
    exact eq'
  obtain ⟨s,hs⟩ := f.surjective ⟨_,mem⟩
  refine ⟨s,?_⟩
  change (f s : Vec k 3)-a • e=l
  rw [hs]
  exact add_sub_cancel_right .. 

theorem criticalStationary_polynomials (r u : Vec k 3) (nu : u≠0) (j m : Fin 3) :
    ∃ F : Fin 20 → Poly k 12,(∀ i,(F i).totalDegree≤2) ∧
    ∀ (c a b : k) (h : Vec k 2) (d : Vec k 5) (l : Vec k 3),
      let t := a • Pi.single j 1+b • Pi.single m 1
      let p := c • r
      let y := M.criticalMap p h t
      dot l u+M.oppositePairing t u (p,d,h)=0 →
      ∃ x, (fun i ↦ eval x (F i))=Fin.append (Fin.append (Fin.append p h) (Fin.append y.1 y.2)) (Fin.append d l) := by
  classical
  obtain ⟨G,deg,read⟩ := M.criticalRay_polynomials r j m
  obtain ⟨T,e,freq⟩ := twistPlane u nu
  let f (i : Fin 5) : Module.Dual k (Vec k 12) := LinearMap.proj (i.castAdd 7)
  let hd (i : Fin 5) : Module.Dual k (Vec k 12) := LinearMap.proj ((i.castAdd 2).natAdd 5)
  let hz (i : Fin 2) : Module.Dual k (Vec k 12) := LinearMap.proj ((i.natAdd 5).natAdd 5)
  let H := LinearMap.pi (![f 1,f 2] : Fin 2 → Module.Dual k (Vec k 12))
  let D := LinearMap.pi hd
  let Z := LinearMap.pi hz
  let params := ((f 0).smulRight r).prod (D.prod H)
  let coeff (i : Fin 3) := functionalPolynomial ((M.oppositePairing (Pi.single i 1) u).comp params)
  let pair := X ((3:Fin 5).castAdd 7)*coeff j+X ((4:Fin 5).castAdd 7)*coeff m
  let perp (i : Fin 3) := functionalPolynomial (((LinearMap.proj i).comp T).comp Z)
  let last (i : Fin 3) := perp i-C (e i)*pair
  let F := Fin.append (fun i ↦ rename (Fin.castAdd 7) (G i)) (Fin.append (fun i ↦ functionalPolynomial (hd i)) last)
  have hp : pair.IsHomogeneous 2 :=
    ((isHomogeneous_X k _).mul (functionalPolynomial_hom _)).add ((isHomogeneous_X k _).mul (functionalPolynomial_hom _))
  refine ⟨F,?_,?_⟩
  · intro i
    cases i using Fin.addCases (m:=12) (n:=8) with
    | left i =>
      simp only [F,Fin.append_left]
      exact (MvPolynomial.totalDegree_rename_le (Fin.castAdd 7) (G i)).trans (deg i)
    | right i =>
      cases i using Fin.addCases (m:=5) (n:=3) with
      | left i =>
        simp only [F,Fin.append_right,Fin.append_left]
        exact (functionalPolynomial_hom (hd i)).totalDegree_le.trans (by decide)
      | right i =>
        simp only [F,Fin.append_right]
        exact (totalDegree_sub ..).trans (max_le ((functionalPolynomial_hom _).totalDegree_le.trans (by decide))
          (hp.C_mul (e i)).totalDegree_le)
  intro c a b h d l t p y stationary
  obtain ⟨s,hs⟩ := freq l _ stationary
  let z : Vec k 5 := ![c,h 0,h 1,a,b]
  let x : Vec k 12 := Fin.append z (Fin.append d s)
  have xz : x ∘ Fin.castAdd 7=z := funext (Fin.append_left z (Fin.append d s))
  have dp (i) : hd i x=d i := by simp [hd,x]
  have sp (i) : hz i x=s i := by simp [hz,x]
  have ff (i) : f i x=z i := by simp [f,x]
  have Hx : H x=h := by funext i;fin_cases i <;> simp [H,z,ff]
  have dx : D x=d := funext dp
  have zx : Z x=s := funext sp
  have px : params x=(p,d,h) := by
    change (f 0 x • r,D x,H x)=_
    rw [ff,dx,Hx]
    rfl
  have ep : eval x pair=M.oppositePairing t u (p,d,h) := by
    simp only [pair,map_add,map_mul,eval_X,coeff,eval_functionalPolynomial,LinearMap.comp_apply,px]
    rw [show x ((3:Fin 5).castAdd 7)=a from (congrFun xz 3),show x ((4:Fin 5).castAdd 7)=b from (congrFun xz 4)]
    exact (M.oppositePairing_add_smul ..).symm
  refine ⟨x,funext (fun i ↦ ?_)⟩
  cases i using Fin.addCases (m:=12) (n:=8) with
  | left i =>
    simp only [F,Fin.append_left,eval_rename,xz]
    exact congrFun (read c a b h) i
  | right i =>
    cases i using Fin.addCases (m:=5) (n:=3) with
    | left i => simp only [F,Fin.append_right,Fin.append_left,eval_functionalPolynomial,dp]
    | right i =>
      simp only [F,Fin.append_right,last,map_sub,perp,eval_functionalPolynomial,LinearMap.comp_apply,LinearMap.proj_apply,zx,
        map_mul,eval_C,ep]
      rw [mul_comm]
      exact congrFun hs i

end DimensionGrowth.SixPolarBinaryModel
