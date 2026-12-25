# Asset Forge

A 3D studio that runs in a browser tab: modelling, sculpting, materials, animation, and export to GLB, OBJ, STL, PLY, DAE, USDZ and Blender.

**Try it online: https://asset-forge-studio.vercel.app**

## Run it

There is no build step. Serve the folder and open it:

```bash
npx serve .
```

Describing a model in words uses Claude, and that only works when the app runs as a Claude artifact. Everything else works anywhere.

## Sculpting

**By hand.** Select an object and press Tab, or pick Add → Sculpt → Clay ball. There are eleven brushes: draw, clay, crease, inflate, smooth, flatten, scrape, pinch, grab, hook and mask. Strokes mirror left to right, Ctrl+Z steps back one stroke, and Remesh melts overlapping parts into one even skin.

**From clay data.** A model can also be written as a list of strokes, such as balls, paths, boxes and rings that melt together or carve each other away. `sculpt.js` turns that into a dense mesh. It then makes a light copy for games, unwraps it, and bakes the detail into colour, normal, roughness, metal and glow textures. Claude uses the same format through the `sculpt` tool. Add → Sculpt has six ready examples.

A game-quality model has about 14,000 triangles and 1024 px textures. Making one took between 34 and 89 seconds on a laptop with a Core i3-10110U.

## Files

| File | What it holds |
| --- | --- |
| `index.html` | The studio |
| `sculpt.js` | The sculpting engine. It has no dependencies and also runs in Node |
| `sculpts.js` | The six example sculpts |

The triangle reduction step uses [meshoptimizer](https://github.com/zeux/meshoptimizer) (MIT), loaded from a CDN. Without a connection the model comes out coarser.
