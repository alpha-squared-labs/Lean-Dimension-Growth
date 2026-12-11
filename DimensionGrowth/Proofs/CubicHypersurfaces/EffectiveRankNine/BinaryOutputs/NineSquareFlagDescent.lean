/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputSingularSpan
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputHeightBudget
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! Descent of a geometric nonzero square over the finite residue field.
Polarization at a ground point with nonzero output recovers its linear
factor, including when its geometric scalar is not a ground square. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem squareOutput_ground_of_geometric {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)]
    [NeZero (2:Alg k)] [NeZero (3:Alg k)] {n R : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    (cod : singularCodim F 3) {H : Submodule k (Vec k n)} {A S : Submodule (Alg k) (Vec (Alg k) n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) R) (width : finrank (Alg k) S+3=n)
    (sq : nonzeroSquareOutput (geometric F) S (baseSpace H)) :
    ∃ U A₀ : Submodule k (Vec k n),baseSpace U=S ∧ normalFlag F A₀ U H R ∧ nonzeroSquareOutput F U H := by
  obtain ⟨v,vh,f,fv,square,active⟩ := sq
  have dims := flag.2.2.1
  have intrinsic := squareOutput_reducedSingularSpan_of_odd hom cod flag (by omega) f v vh fv square active
  let U := planeFieldPoints k S
  have descended : baseSpace U=S := intrinsicNormalFlag_span_descends flag intrinsic
  obtain ⟨A₀,ground⟩ := normalFlag_ground_of_span hom (descended ▸ flag)
  obtain ⟨a,ha,na⟩ := active
  obtain ⟨d,ds,p,ph,tr⟩ := normalFlag_positive_ground hom ground.2.1
    ⟨a,descended.symm ▸ ha,v,vh,na⟩
  let η := algebraMap k (Alg k)
  let lift := extendVec (n:=n) η
  have hs {s : Vec k n} (m : s∈U) : lift s∈S := descended ▸ Submodule.subset_span ⟨s,m,rfl⟩
  have hh {s : Vec k n} (m : s∈H) : lift s∈baseSpace H := Submodule.subset_span ⟨s,m,rfl⟩
  let b := fun s : Vec k n ↦ eval v (polar (geometric F) (lift s))
  have read (s : Vec k n) (h : s∈U) (x : Vec k n) (m : x∈H) :
      η (eval x (polar F s))=(f (lift x))^2*b s :=
    (evalPolar_extension η F x s).trans (square (lift s) (hs h) (lift x) (hh m))
  let Q := polar F d
  let t := eval p Q
  have nt : η t≠0 := (map_ne_zero η).mpr tr
  have rt : η t=(f (lift p))^2*b d := read d ds p ph
  have fp : f (lift p)≠0 := fun zero ↦ nt (by rw [rt,zero,zero_pow (by decide : 2≠0),zero_mul])
  let l := dotProductEquiv k (Fin n) ((quadricHessian k n Q)*ᵥp)
  let g := (2*t)⁻¹ • l
  have value (x : Vec k n) (xh : x∈H) : η (g x)=f (lift x)/f (lift p) := by
    have add := quadric_normalIncrement (cubicPolar_homogeneous hom d) x p
    have delta : l x=eval (x+p) Q-eval x Q-eval p Q := by
      change ((quadricHessian k n Q)*ᵥp) ⬝ᵥ x=_
      linear_combination -add
    have addLift : lift (x+p)=lift x+lift p := funext fun i ↦ η.map_add (x i) (p i)
    have lval : η (l x)=2*f (lift x)*f (lift p)*b d := by
      rw [delta,map_sub,map_sub,read d ds _ (H.add_mem xh ph),read d ds _ xh,read d ds _ ph,addLift,map_add]
      ring
    change η ((2*t)⁻¹*l x)=_
    rw [map_mul,map_inv₀,map_mul,map_ofNat,lval]
    field_simp [nt,fp,NeZero.ne (2:Alg k)]
    rw [rt]
    ring
  have gp : g p=1 := η.injective (by rw [value p ph,div_self fp,map_one])
  refine ⟨U,A₀,descended,ground,p,ph,g,gp,?_,d,ds,tr⟩
  intro s sm x xm
  apply η.injective
  rw [map_mul,map_pow,value x xm,read s sm x xm,read s sm p ph]
  field_simp [fp]

end DimensionGrowth
