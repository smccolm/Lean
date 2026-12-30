import GaussianModel.Foundations.Sheaves.Construction.Existence
import GaussianModel.Foundations.Sheaves.Construction.Embeddings
import GaussianModel.Foundations.Sheaves.Construction.Tensor

namespace GaussianFoundations

noncomputable instance (priority := 50) World.sheaves (L : Lin) [World L] : Sheaves L :=
  let _ := (Sheaf.Build.nonempty_core L).some
  let _ := (Sheaf.Build.nonempty_moves L).some
  Classical.choice ⟨Sheaf.Build.sheaves L⟩

end GaussianFoundations
