import Model.Sha256

namespace Model.Sha256

#guard hex [] == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

#guard hex "abc".toUTF8.data.toList == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

end Model.Sha256
