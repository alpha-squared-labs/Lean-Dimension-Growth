/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseFourOutputs
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularLinearSpaceSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel

/-! Bounded-norm good reduction for the geometric plane in the original
four-normal system and for the singular codimension in the count with a plane in the base. -/
public noncomputable section
open Module Matrix MvPolynomial NumberField
namespace DimensionGrowth

private theorem planeBase_frame {k : Type} [Field k] {f : ℕ} (M : NormalForms k 4 f) :
    containsPlane M.base ↔ ∃ A : Matrix (Fin 4) (Fin 3) k,3≤A.rank ∧ ∀ x i,eval (A *ᵥ x) (M.outputs i)=0 := by
  constructor
  · rintro ⟨U,dim,plane⟩
    let b := finBasisOfFinrankEq k U dim
    let A : Matrix (Fin 4) (Fin 3) k := Matrix.of (fun i j ↦ (b j).val i)
    have range : A.mulVecLin.range=U := by
      rw [A.range_mulVecLin,show A.col=U.subtype ∘ b from rfl,Set.range_comp,←Submodule.map_span,b.span_eq,
        Submodule.map_top,U.range_subtype]
    refine ⟨A,by rw [←finrank_range_mulVecLin,range,dim],fun x i ↦ ?_⟩
    exact congrFun (quaternaryBaseLine_values M U plane _ (range ▸ LinearMap.mem_range_self A.mulVecLin x)) i
  · rintro ⟨A,rk,van⟩
    have dim := (A.rank_le_card_width.trans_eq (Fintype.card_fin _)).antisymm rk
    refine ⟨A.mulVecLin.range,(finrank_range_mulVecLin _).trans dim,fun p hp ↦ ?_⟩
    obtain ⟨x,eq⟩ := hp
    change M.mapValue p.rep=0
    rw [←eq]
    exact funext (van x)

/-- Tests in the coefficients of the quadratic outputs for the existence
of a geometric projective plane in their common base. -/
theorem planeBase_outputTests (f : ℕ) : NormalOutputTests 4 f (fun _ _ M ↦ containsPlane M.base) := by
  intro R _ Q
  obtain ⟨T,transfer⟩ := linearSpaceInSystem_reductionTests 3 Q
  refine ⟨T,?_⟩
  intro k l _ _ _ _ α β same M N before after plane
  apply (planeBase_frame N).mpr
  obtain ⟨A,rk,van⟩ := (planeBase_frame M).mp plane
  obtain ⟨B,full,keep⟩ := (transfer k l α β same).mp
    ⟨A,rk,fun x i ↦ by simpa only [←before i] using van x i⟩
  exact ⟨B,full,fun x i ↦ by rw [←after i];exact keep x i⟩

/-- One algebraic integer of bounded norm preserves the marked plane,
geometric integrality, effective dimension, and singular codimension at both primes. -/
theorem planeBase_reductionCertificate (K : Type) [Field K] [NumberField K] (n f : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → (singularCodim g 3 ∧ geomNormal g 4 f fun M ↦ containsPlane M.base) →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l]
        (ρ : 𝓞 K →+* l),ρ z≠0 → let G := map ρ F
          geoForm 3 G ∧ effective G=effective g ∧ singularCodim G 3 ∧ geomNormal G 4 f (fun M ↦ containsPlane M.base) := by
  obtain ⟨a,frame⟩ := normalPresentation_outputCertificate K n 4 f _ (planeBase_outputTests f)
  obtain ⟨b,geometry⟩ := cubicGeometry_reductionCertificate K n
  refine ⟨a+b,?_⟩
  rintro F T big hom width g geo ⟨⟨d,dim,expected⟩,M,present,shape⟩
  obtain ⟨u,nu,hu,keep⟩ := frame F T big hom width geo M present
  obtain ⟨v,nv,hv,cone⟩ := geometry F T big hom.totalDegree_le (fun i _ ↦ width i)
  refine ⟨u*v,mul_ne_zero nu nv,?_,?_⟩
  · rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
    exact mul_le_mul hu hv (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  intro l _ ρ good
  rw [map_mul,mul_ne_zero_iff] at good
  obtain ⟨geo',eff,N,pres,_,mark⟩ := keep l ρ good.1
  exact ⟨geo',eff,⟨d,((cone l ρ good.2).2).trans dim,expected⟩,N,pres,mark shape⟩

end DimensionGrowth
