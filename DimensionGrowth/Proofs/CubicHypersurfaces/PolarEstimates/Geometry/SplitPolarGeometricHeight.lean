/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SplitPolarFrameHeight
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalHeightAlternatives

/-! Both factors of the polar are measured on the very same geometric
flag. All four planes, the three covectors and their nonvanishing
witnesses can be defined over a common finite extension. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

theorem splitPolar_geometricHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K n) (H : Submodule K (Vec K n))
      (T S S' : Submodule (Alg K) (Vec (Alg K) n)) (w z m : Vec (Alg K) n →ₗ[Alg K] Alg K),
      F.IsHomogeneous 3 → finrank K H+1=n → baseSpace H ⊓ w.ker=T → T ⊓ z.ker=S → T ⊓ m.ker=S' →
      (∃ d∈baseSpace H,w d≠0) → (∃ x∈T,z x≠0) → (∃ x∈T,m x≠0) →
      (∀ d∈baseSpace H, ∀ x∈T, eval x (polar (geometric F) d)=w d*(z x*m x)) →
      geometricPlaneHeight K S*geometricPlaneHeight K S' ≤
        C*coeffHeight F*planeHeight H*geometricPlaneHeight K T := by
  classical
  obtain ⟨c,hc,field⟩ := splitPolar_fieldHeight n
  refine ⟨c^finrank ℚ K,one_le_pow₀ hc,?_⟩
  intro F H T S S' w z m hom size wT zS mS dw xz xm formula
  obtain ⟨d,dh,nd⟩ := dw
  obtain ⟨x,xt,nx⟩ := xz
  obtain ⟨y,yt,ny⟩ := xm
  let cov : Fin 3 → (Vec (Alg K) n →ₗ[Alg K] Alg K) := ![w,z,m]
  let row (i : Fin 3) := (dotProductEquiv (Alg K) (Fin n)).symm (cov i)
  let point : Fin 3 → Vec (Alg K) n := ![d,x,y]
  let scalars : (Fin 3 × Fin n) ⊕ (Fin 3 × Fin n) → Alg K :=
    Sum.elim (fun t ↦ row t.1 t.2) (fun t ↦ point t.1 t.2)
  obtain ⟨L,fd,_,contains,model⟩ := commonField_geometricPlanes K
    (fun i : Fin 4 ↦ ![baseSpace H,T,S,S'] i) scalars
  let _ : FiniteDimensional K L := fd
  let _ : NumberField L := NumberField.of_module_finite K L
  let φ := L.val.toRingHom
  let ext := extendVec (n:=n) φ
  let plane (P : Submodule (Alg K) (Vec (Alg K) n)) := planeFieldPoints L P
  let rows (i : Fin 3) (j : Fin n) : L := ⟨row i j,contains (.inl (i,j))⟩
  let points (i : Fin 3) (j : Fin n) : L := ⟨point i j,contains (.inr (i,j))⟩
  let f (i : Fin 3) := dotProductEquiv L (Fin n) (rows i)
  have mapF (i : Fin 3) (u : Vec L n) : φ (f i u)=cov i (ext u) := by
    change φ (rows i ⬝ᵥ u)=_
    rw [φ.map_dotProduct]
    exact DFunLike.congr_fun ((dotProductEquiv (Alg K) (Fin n)).apply_symm_apply (cov i)) (ext u)
  have refPoint (i : Fin 3) : ext (points i)=point i := rfl
  have kernels {A B : Submodule (Alg K) (Vec (Alg K) n)} (i : Fin 3) (h : A ⊓ (cov i).ker=B) :
      plane A ⊓ (f i).ker=plane B := by
    ext u
    rw [←h]
    change (ext u∈A ∧ f i u=0) ↔ (ext u∈A ∧ cov i (ext u)=0)
    rw [←mapF,map_eq_zero_iff φ φ.injective]
  have witness (i : Fin 3) (P : Submodule (Alg K) (Vec (Alg K) n)) (hp : point i∈P) (nz : cov i (point i)≠0) :
      ∃ u∈plane P, f i u≠0 := by
    refine ⟨points i,hp,fun h ↦ nz ?_⟩
    rw [←refPoint,←mapF,h,map_zero]
  let G := MvPolynomial.map (algebraMap K L) F
  have eqG : MvPolynomial.map φ G=geometric F := by
    rw [show G=_ from rfl,MvPolynomial.map_map]
    exact congrArg (fun ι : K →+* Alg K ↦ MvPolynomial.map ι F) (RingHom.ext L.val.commutes)
  have polarF (u : Vec L n) (hu : u∈plane (baseSpace H)) (v : Vec L n) (hv : v∈plane T) :
      eval v (polar G u)=f 0 u*(f 1 v*f 2 v) := by
    apply φ.injective
    rw [evalPolar_extension,eqG,map_mul,map_mul,mapF,mapF,mapF]
    exact formula (ext u) hu (ext v) hv
  have hm : planeFieldExtension (Alg K) (plane (baseSpace H))=baseSpace H := model 0
  have dim : finrank L (plane (baseSpace H))=finrank K H := by
    rw [←planeFieldExtension_finrank (L:=Alg K),hm,baseSpace_finrank]
  have fieldBound := field L G (plane (baseSpace H)) (plane T) (plane S) (plane S') (f 0) (f 1) (f 2)
    (hom.map _) (dim ▸ size) (kernels 0 wT) (kernels 1 zS) (kernels 2 mS)
    (witness 0 _ dh nd) (witness 1 _ xt nx) (witness 2 _ yt ny) polarF
  let J := geometricPlaneHeight (n:=n) K
  let q := finrank K L
  have nq : q≠0 := finrank_pos.ne'
  have heights (U : Submodule (Alg K) (Vec (Alg K) n)) (md : planeFieldExtension (Alg K) (plane U)=U) :
      (J U)^q=planeHeight (plane U) := by
    rw [show J U=(planeHeight (plane U))^((q:ℝ)⁻¹) from geometricPlaneHeight_eq U L md]
    exact Real.rpow_inv_natCast_pow (Height.mulHeight_pos _).le nq
  change J S*J S' ≤ c^finrank ℚ K*coeffHeight F*planeHeight H*J T
  rw [←geometricPlaneHeight_baseSpace H]
  change _ ≤ c^finrank ℚ K*coeffHeight F*J (baseSpace H)*J T
  have jp (U : Submodule (Alg K) (Vec (Alg K) n)) : 0 ≤ J U := zero_le_one.trans (geometricPlaneHeight_one_le U)
  have cf : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
  have pos : 0 ≤ c^finrank ℚ K*coeffHeight F*J (baseSpace H)*J T :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hc) _) cf) (jp _)) (jp _)
  apply le_of_pow_le_pow_left₀ nq pos
  rw [show G=_ from rfl,coefficientHeight_extension,←finrank_mul_finrank ℚ K L,pow_mul] at fieldBound
  simpa only [mul_pow,heights S (model 2),heights S' (model 3),heights T (model 1),heights (baseSpace H) hm] using fieldBound

end DimensionGrowth
