/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricCentreSurfacePresentation
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistAffineLines
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The phase on a transverse plane with fixed nonzero first normal coordinate.
Scaling the other two normal coordinates by the first leaves a full affine grid. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineSquarePlane
variable {k : Type} [Field k]

def normal (y : k) (z : Vec k 2) : Vec k 3 := y • Fin.cons 1 z

def completed (M : Mat k 6) (J : Vec k 6 →ₗ[k] Vec k 6) (B : Fin 6 → Poly k 3)
    (c : Poly k 3) (σ y : k) (v : Vec k 6) (l : Vec k 3) (z : Vec k 2) : k :=
  let t := normal y z
  σ*eval t c+dot l t-quad M (J (v+σ • quadricZeroCentreOutputs B t))/(4*(σ*y))

theorem polynomial (M : Mat k 6) (J : Vec k 6 →ₗ[k] Vec k 6) (B : Fin 6 → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (σ y : k) (v : Vec k 6) (l : Vec k 3) :
    ∃ P : Poly k 2,P.totalDegree≤4 ∧ ∀ z,eval z P=completed M J B c σ y v l z := by
  let T : Fin 3 → Poly k 2 := Fin.cons (C y) (fun i ↦ C y*X i)
  have degT (i) : (T i).totalDegree≤1 := by
    cases i using Fin.cases with
    | zero => simp [T]
    | succ i => exact (totalDegree_mul ..).trans (by simp)
  have pull (g : Poly k 3) : (aeval T g).totalDegree≤g.totalDegree :=
    (totalDegree_aeval_le (D:=1) g (fun i _ ↦ degT i)).trans (by simp)
  have et (z : Vec k 2) : eval z ∘ T=normal y z := by
    funext i
    cases i using Fin.cases <;> simp [T,normal]
  have ev (z : Vec k 2) (g : Poly k 3) : eval z (aeval T g)=eval (normal y z) g := by
    change aeval z (aeval T g)=aeval (normal y z) g
    rw [comp_aeval_apply]
    exact congrArg (fun v ↦ aeval v g) (et z)
  let V (i : Fin 6) := C (v i)+C σ*aeval T (B i)
  let W := J.toMatrix'.map C *ᵥ V
  let G := W ⬝ᵥ (M.map C *ᵥ W)
  let D := (fun i ↦ C (l i)) ⬝ᵥ T
  let P := C σ*aeval T c+D-C ((4*(σ*y))⁻¹)*G
  have cm (a : k) (p : Poly k 2) : (C a*p).totalDegree≤p.totalDegree := (totalDegree_mul ..).trans (by simp)
  have matrixDeg (A : Mat k 6) (U : Fin 6 → Poly k 2) (d : ℕ) (bound : ∀ i,(U i).totalDegree≤d) (i) :
      ((A.map C *ᵥ U) i).totalDegree≤d := totalDegree_finsetSum_le (fun j _ ↦ (cm _ _).trans (bound j))
  have vd i : (V i).totalDegree≤2 := (totalDegree_add ..).trans (max_le (by simp)
    ((cm _ _).trans ((pull _).trans (bh i).totalDegree_le)))
  have wd := matrixDeg J.toMatrix' V 2 vd
  have gd : G.totalDegree≤4 := totalDegree_finsetSum_le fun i _ ↦
    (totalDegree_mul ..).trans (add_le_add (wd i) (matrixDeg M W 2 wd i))
  have dd : D.totalDegree≤1 := totalDegree_finsetSum_le fun i _ ↦ (cm _ _).trans (degT i)
  refine ⟨P,(totalDegree_sub ..).trans (max_le ((totalDegree_add ..).trans (max_le
    ((cm _ _).trans ((pull c).trans (ch.totalDegree_le.trans (by decide)))) (dd.trans (by decide)))) ((cm _ _).trans gd)),?_⟩
  intro z
  let w := v+σ • quadricZeroCentreOutputs B (normal y z)
  have vval : eval z ∘ V=w := by funext i;simp [V,w,quadricZeroCentreOutputs,ev]
  have matrixVal (A : Mat k 6) (U : Fin 6 → Poly k 2) :
      eval z ∘ (A.map C *ᵥ U)=A *ᵥ (eval z ∘ U) := by
    funext i
    change eval z ((A.map C *ᵥ U) i)=_
    rw [RingHom.map_mulVec,show (A.map C).map (eval z)=A from by ext;simp]
  have wval : eval z ∘ W=J w := by rw [show W=_ from rfl,matrixVal,vval,J.toMatrix'_mulVec]
  have gval : eval z G=quad M (J w) := by rw [show G=_ from rfl,RingHom.map_dotProduct,matrixVal M W,wval];rfl
  have dval : eval z D=dot l (normal y z) := by rw [show D=_ from rfl,RingHom.map_dotProduct,et];simp only [Function.comp_def,eval_C];rfl
  simp only [P,map_sub,map_add,map_mul,ev,dval,gval,eval_C,completed,w,div_eq_mul_inv]
  ring

theorem stationary [Fintype k] (F : Poly k 9) (M : Mat k 6) (sym : M.IsSymm)
    (J : Vec k 6 →ₗ[k] Vec k 6) (right : ∀ w∈M.mulVecLin.range,M *ᵥ J w=w)
    (B : Fin 6 → Poly k 3) (c : Poly k 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun u ↦ eval u c) x t)
    (σ y : k) (ns : σ≠0) (ny : y≠0) (v : Vec k 6) (l : Vec k 3) (z : Vec k 2)
    (hit : v+σ • quadricZeroCentreOutputs B (normal y z)∈M.mulVecLin.range)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) :
    quadricCentredRay F ψ σ v l (normal y z)=ψ (completed M J B c σ y v l z)*
      ((quadraticChar k (σ*y):ℂ)^M.rank*∑ x : Vec k 6,ψ (quad M x)) := by
  let t := normal y z
  let w := v+σ • quadricZeroCentreOutputs B t
  have head : t 0=y := by simp [t,normal]
  have freq : quadricCentreFrequency M B 0 v t 0 σ 0=w := by simp [quadricCentreFrequency,w]
  have scale : quadricCentreCoefficient t 0 σ 0=σ*y := by simp [quadricCentreCoefficient,head]
  have eq := quadricRegularCentre_stationaryPhase ψ nt odd M sym B (fun u ↦ eval u c) 0 v t 0 l σ 0
    (by rw [scale];exact mul_ne_zero ns ny) (J w) ((right w hit).trans freq.symm)
  have constant : quadricCentrePhase M B (fun u ↦ eval u c) 0 v t 0 l σ 0 0=σ*eval t c+dot l t := by
    simp [quadricCentrePhase,quadricZeroCentreModel,quad,dot]
  rw [scale,constant] at eq
  simpa only [quadricCentredRay,quadricCentrePhase,zero_mul,add_zero,model,completed,t,w] using eq

end DimensionGrowth.NineSquarePlane
