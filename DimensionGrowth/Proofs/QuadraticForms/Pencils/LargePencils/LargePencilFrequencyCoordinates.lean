/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports

/-! The Fourier support estimate uses the normal frequency as its last
block. Fixing the two scalars preserves the codimension of that support
in the full space of original displacements and frequencies. -/
@[expose] public noncomputable section
namespace DimensionGrowth.Pencil
variable {K : Type} [Field K]

private def leftBlock (r s : ℕ) : Vec K (r+s) →ₗ[K] Vec K r :=
  LinearMap.funLeft K K (Fin.castAdd s)
private def rightBlock (r s : ℕ) : Vec K (r+s) →ₗ[K] Vec K s :=
  LinearMap.funLeft K K (Fin.natAdd r)
private def joinBlocks {p r s : ℕ} (L : Vec K p →ₗ[K] Vec K r) (R : Vec K p →ₗ[K] Vec K s) :
    Vec K p →ₗ[K] Vec K (r+s) :=
  (splitEndpointCoordinates K r s).symm.toLinearMap.comp (L.prod R)

private def assocBlocks (r s t : ℕ) : Vec K (r+(s+t)) →ₗ[K] Vec K ((r+s)+t) :=
  let w := rightBlock r (s+t)
  joinBlocks (joinBlocks (leftBlock r (s+t)) ((leftBlock s t).comp w)) ((rightBlock s t).comp w)

private theorem left_append {α : Type} {r s : ℕ} (x : Vec α r) (y : Vec α s) :
    front (n:=s) (Fin.append x y)=x := funext (Fin.append_left x y)
private theorem right_append {α : Type} {r s : ℕ} (x : Vec α r) (y : Vec α s) :
    back (m:=r) (Fin.append x y)=y := funext (Fin.append_right x y)

private theorem assoc_apply {r s t : ℕ} (x : Vec K (r+(s+t))) :
    assocBlocks r s t x=Fin.append (Fin.append (front x) (front (n:=t) (back x))) (back (m:=s) (back x)) := rfl

private theorem assoc_onto (r s t : ℕ) : Function.Surjective (assocBlocks (K:=K) r s t) := by
  intro y
  refine ⟨Fin.append (front (n:=s) (front (n:=t) y))
    (Fin.append (back (m:=r) (front (n:=t) y)) (back (m:=r+s) y)),?_⟩
  have pack {a b} (x : Vec K (a+b)) : Fin.append (front (n:=b) x) (back (m:=a) x)=x := Fin.append_castAdd_natAdd
  simp only [assoc_apply,left_append,right_append,pack]

/-- The fibre in the two genuine endpoint scalars over the original
displacement and frequency. The support is supplied in Fourier coordinates. -/
def normalScalarFibre {m : ℕ} (E : Set (Vec K ((2+((m+2)+m))+2)))
    (z : Vec K ((m+2)+(m+2))) : Set (Vec K 2) :=
  {a | Fin.append (Fin.append a (Fin.append (front z) (front (n:=2) (back z))))
      (back (m:=m) (back z))∈E}

/-- Uniform complexity of the joint support and codimension on each
geometric scalar slice. The input only needs the two normal frequencies
to have codimension j at fixed scalars, displacement and tangent frequency. -/
theorem normalScalarFibre_support [IsAlgClosed K] {m j b : ℕ} (cap : j≤2)
    (E : Set (Vec K ((2+((m+2)+m))+2))) (size : complexity E b)
    (fibres : ∀ u, codimAtLeast {l | Fin.append u l∈E} j) :
    complexity (joint (normalScalarFibre E)) ((((m+2)+(m+2))+2)+b) ∧
    ∀ a,codimAtLeast {z | a∈normalScalarFibre E z} j := by
  let s := (m+2)+m
  let base := assocBlocks (K:=K) (m+2) m 2
  let regroup := assocBlocks (K:=K) 2 s 2
  let z := leftBlock (K:=K) ((m+2)+(m+2)) 2
  let a := rightBlock (K:=K) ((m+2)+(m+2)) 2
  let reorder := regroup.comp (joinBlocks a (base.comp z))
  have read (u : Vec K (2+(s+2))) : regroup u=
      Fin.append (Fin.append (front u) (front (n:=2) (back u))) (back (m:=s) (back u)) := rfl
  constructor
  · have same : joint (normalScalarFibre E)=reorder ⁻¹' E := by
      ext y
      change _ ↔ regroup (Fin.append (back (m:=(m+2)+(m+2)) y) (base (front (n:=2) y)))∈E
      rw [read,left_append,right_append]
      change _ ↔ Fin.append (Fin.append _ (front (n:=2) (assocBlocks (m+2) m 2 _))) (back (m:=s) (assocBlocks (m+2) m 2 _))∈E
      simp only [assoc_apply,left_append,right_append]
      rfl
    exact same ▸ complexity_linearPullback reorder size
  intro scalar
  let Y := {v : Vec K (s+2) | regroup (Fin.append scalar v)∈E}
  have cy : complexity Y ((2+(s+2))+b) := (complexity_linearPullback regroup size).fibre scalar
  have dy := incidence_dimension_over_head (m:=s) (n:=2) (a:=s) (d:=2-j) Y cy Set.univ
    (dimAtMost_of_affineDim_le _ (affineDim_univ s).le) (fun _ _ ↦ Set.mem_univ _) (fun v ↦ by
      change dimAtMost {l | regroup (Fin.append scalar (Fin.append v l))∈E} _
      simp only [read,left_append,right_append]
      rcases fibres (Fin.append scalar v) with empty | ⟨_,dim⟩
      · exact Or.inl empty
      · exact dimAtMost_of_affineDim_le _ dim)
  have cod : codimAtLeast Y j := Or.inr ⟨by omega,by
    rw [show s+2-j=s+(2-j) by omega]
    exact affineDim_le_of_dimAtMost dy⟩
  have eq : {v | scalar∈normalScalarFibre E v}=base ⁻¹' Y := by
    ext v
    change _ ↔ regroup (Fin.append scalar (assocBlocks (m+2) m 2 v))∈E
    simp only [read,left_append,right_append,assoc_apply]
    rfl
  exact eq ▸ codimAtLeast_surjectivePreimage base (assoc_onto (m+2) m 2) cod

/-- Reading the exceptional support on the finite grid uses the actual
endpoint scalars and the two original normal frequencies. -/
theorem normalScalarFibre_grid {k : Type} [Field k] {m : ℕ}
    (E : Set (Vec (Alg k) ((2+((m+2)+m))+2))) (z : Vec k ((m+2)+(m+2))) (a : Vec k 2) :
    geomGrid (normalScalarFibre E (extendVec (algebraMap k (Alg k)) z)) a ↔
    geomGrid E (Fin.append (Fin.append a (Fin.append (front z) (front (n:=2) (back z))))
      (back (m:=m) (back z))) := by
  let ι := algebraMap k (Alg k)
  have pack {r s} (x : Vec k r) (y : Vec k s) :
      extendVec ι (Fin.append x y)=Fin.append (extendVec ι x) (extendVec ι y) := by
    funext i
    cases i using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
  change _ ↔ extendVec ι (Fin.append _ _)∈E
  simp only [pack]
  rfl

end DimensionGrowth.Pencil
