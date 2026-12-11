/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Exactness

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace Stacks.EtaleCohomology

/-- **A finite filtration with constant graded pieces.** `HasConstantFiltration E n K` says that
the abelian sheaf `K` is built from the constant sheaf `E` by `n` successive extensions: it is
zero for `n = 0`, and for `n + 1` it is the middle term of a short exact sequence whose first
term has such a filtration of length `n` and whose last term is the constant sheaf `E`. This is
the shape of the conclusion of Tag 0A3R. -/
def HasConstantFiltration {S : Scheme.{u}} (E : AddCommGrpCat.{u + 1}) :
    ℕ → Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1} → Prop
  | 0, K => IsZero K
  | n + 1, K => ∃ T : ShortComplex (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}),
      T.ShortExact ∧ Nonempty (T.X₂ ≅ K) ∧ HasConstantFiltration E n T.X₁ ∧
        Nonempty (T.X₃ ≅ (constantSheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}).obj E)

end Stacks.EtaleCohomology
